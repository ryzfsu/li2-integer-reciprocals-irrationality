/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082P06U : Rat := ((-12567740144532354249639 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082P06LogArgument : Rat := ((239592169340079451601223141663140702731630321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082P06AtanArgument : Rat := ((-12567740144532354249639 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082P06U_exact : q11EdgeS005G027082X - pinnedEdge 6 = q11EdgeS005G027082P06U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (32 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-12567740144532354249639 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 6) = N3.frac (-12567740144532354249639) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P06U = N3.frac (-12567740144532354249639) (13704999256244439445000) := by simp only [q11EdgeS005G027082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12567740144532354249639 : Int) * 13704999256244439445000 = (-12567740144532354249639 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 6) = q11EdgeS005G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P06LogArgument_exact : q11EdgeS005G027082P06U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P06LogArgument := by
  have hBridge1 : q11EdgeS005G027082P06U = N3.frac (-12567740144532354249639) (13704999256244439445000) := by simp only [q11EdgeS005G027082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12567740144532354249639 : Int) * (-12567740144532354249639 : Int) * (187827004613660638359783856482271908025000000 : Int) = (157948092340490120484317516663140702731630321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06U * q11EdgeS005G027082P06U) = N3.frac (157948092340490120484317516663140702731630321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06U ^ 2) = (q11EdgeS005G027082P06U * q11EdgeS005G027082P06U) := pow_two q11EdgeS005G027082P06U
  have hBridge8 : (q11EdgeS005G027082P06U ^ 2) = N3.frac (157948092340490120484317516663140702731630321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((157948092340490120484317516663140702731630321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P06U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P06LogArgument = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 = (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P06U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P06AtanArgument_exact : q11EdgeS005G027082P06U / q11EdgeS005G027082Y = q11EdgeS005G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P06U = N3.frac (-12567740144532354249639) (13704999256244439445000) := by simp only [q11EdgeS005G027082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12567740144532354249639 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-12567740144532354249639 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06U / q11EdgeS005G027082Y) = N3.frac (-12567740144532354249639) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P06AtanArgument = N3.frac (-12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12567740144532354249639 : Int) * 9035711206075000000000 = (-12567740144532354249639 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P06U / q11EdgeS005G027082Y) = q11EdgeS005G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P06LogK : Int := 0
def q11EdgeS005G027082P06LogDown : Rat := ((5478661249 : Rat) / 4294967296)
def q11EdgeS005G027082P06LogUp : Rat := ((1402537279745 : Rat) / 1099511627776)
def q11EdgeS005G027082P06LogY : Rat := ((1183693953 : Rat) / 9773628545)
theorem q11EdgeS005G027082P06LogK_exact : logRed q11EdgeS005G027082P06LogArgument = q11EdgeS005G027082P06LogK := by
  have hBridge1 : q11EdgeS005G027082P06LogArgument = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (25165096868033844779197941434904190464464081 : Int) * 239592169340079451601223141663140702731630321 + (-32100603226182489238430728391442371672461627 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P06LogArgument.num = (239592169340079451601223141663140702731630321 : Int) ∧ q11EdgeS005G027082P06LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (25165096868033844779197941434904190464464081) (-32100603226182489238430728391442371672461627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 239592169340079451601223141663140702731630321 := by decide +kernel
  have hInt6 : (239592169340079451601223141663140702731630321 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 239592169340079451601223141663140702731630321 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (239592169340079451601223141663140702731630321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P06LogArgument / pow2z (0 : Int)) = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (239592169340079451601223141663140702731630321 : Int) * 3 ≤ (4 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G027082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 187827004613660638359783856482271908025000000 ≤ (239592169340079451601223141663140702731630321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G027082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 239592169340079451601223141663140702731630321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G027082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G027082P06LogDown_exact : rdn (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK) = q11EdgeS005G027082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogArgument = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (239592169340079451601223141663140702731630321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK) = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : (1402537279744 : Int) * 187827004613660638359783856482271908025000000 ≤ (239592169340079451601223141663140702731630321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (239592169340079451601223141663140702731630321 : Int) * 1099511627776 < ((1402537279744 : Int)+1) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK)) = N3.frac (1402537279744) 1099511627776 := root129_rdn_cert (1402537279744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P06LogDown = N3.frac (5478661249) (4294967296) := by simp only [q11EdgeS005G027082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1402537279744 : Int) * 4294967296 = (5478661249 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK)) = q11EdgeS005G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P06LogUp_exact : rup (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK) = q11EdgeS005G027082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogArgument = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (239592169340079451601223141663140702731630321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (239592169340079451601223141663140702731630321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK) = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : ((1402537279745 : Int)-1) * 187827004613660638359783856482271908025000000 < (239592169340079451601223141663140702731630321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (239592169340079451601223141663140702731630321 : Int) * 1099511627776 ≤ (1402537279745 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK)) = N3.frac (1402537279745) 1099511627776 := root129_rup_cert (1402537279745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P06LogUp = N3.frac (1402537279745) (1099511627776) := by simp only [q11EdgeS005G027082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1402537279745 : Int) * 1099511627776 = (1402537279745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P06LogArgument / pow2z q11EdgeS005G027082P06LogK)) = q11EdgeS005G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P06LogY_exact : logCoordinate q11EdgeS005G027082P06LogDown = q11EdgeS005G027082P06LogY := by
  have hBridge1 : q11EdgeS005G027082P06LogDown = N3.frac (5478661249) (4294967296) := by simp only [q11EdgeS005G027082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((5478661249 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (1183693953 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P06LogDown - (1 : Rat)) = N3.frac (1183693953) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((5478661249 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (9773628545 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P06LogDown + (1 : Rat)) = N3.frac (9773628545) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1183693953 : Int) * 4294967296 * (9773628545 : Int) = (1183693953 : Int) * 4294967296 * (9773628545 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P06LogDown - (1 : Rat)) / (q11EdgeS005G027082P06LogDown + (1 : Rat))) = N3.frac (1183693953) (9773628545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P06LogDown = ((q11EdgeS005G027082P06LogDown - (1 : Rat)) / (q11EdgeS005G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P06LogDown = N3.frac (1183693953) (9773628545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1183693953 : Int) * 9773628545 = (1183693953 : Int) * 9773628545 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P06LogDown = q11EdgeS005G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P06LogH0 : Rat := ((615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668 : Rat) / 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125)
def q11EdgeS005G027082P06LogH1 : Rat := ((6468191905675911724843939773066357940887879311801027428645139259346095629516486381 : Rat) / 19233512945429320767063470236514326948293475358835057391414875266293894066777734375)
def q11EdgeS005G027082P06LogH2 : Rat := ((13565447872872744971303892224957448586472200988477999172092128 : Rat) / 67115943664199708938891376663112823084959575709836404180578125)
def q11EdgeS005G027082P06LogH3 : Rat := ((101531621256353190804567415957977102304567 : Rat) / 702609539929079362023464222043490098498125)
def q11EdgeS005G027082P06LogH4 : Rat := ((1063372146661345883156 : Rat) / 9456857678628242885475)
def q11EdgeS005G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P06LogP1 : Rat := ((1401131374368766209 : Rat) / 95523814935638817025)
def q11EdgeS005G027082P06LogP2 : Rat := ((1963169128240507686337870848900231681 : Rat) / 9124799219858173532772262623941429850625)
def q11EdgeS005G027082P06LogP3 : Rat := ((2750657858769955174063228870480305730198409950224067329 : Rat) / 871635632002593622583004891728737962142332152075797456890625)
def q11EdgeS005G027082P06LogP4 : Rat := ((3854033026076594913788274802811770844559345779458963519722288055476085761 : Rat) / 83261960802724332324950087603958125317287772116169079616514611542397809812890625)
def q11EdgeS005G027082P06LogP5 : Rat := ((5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049 : Rat) / 7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625)
def q11EdgeS005G027082P06LogP6 : Rat := ((7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241 : Rat) / 759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625)
theorem q11EdgeS005G027082P06LogH6_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 6 0 = q11EdgeS005G027082P06LogH6 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P06LogH5_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 5 1 = q11EdgeS005G027082P06LogH5 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95523814935638817025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH6)) = q11EdgeS005G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 5 0 q11EdgeS005G027082P06LogH6 q11EdgeS005G027082P06LogH5 q11EdgeS005G027082P06LogH6_exact hBridge32
theorem q11EdgeS005G027082P06LogH4_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 4 2 = q11EdgeS005G027082P06LogH4 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH4 = N3.frac (1063372146661345883156) (9456857678628242885475) := by simp only [q11EdgeS005G027082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1050761964292026987275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (1 : Int) * (1050761964292026987275 : Int) = (1401131374368766209 : Int) * 95523814935638817025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH5) = N3.frac (1401131374368766209) (1050761964292026987275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1050761964292026987275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9456857678628242885475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1050761964292026987275 + (1401131374368766209 : Int) * 9) * (9456857678628242885475 : Int) = (1063372146661345883156 : Int) * 9 * 1050761964292026987275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH5)) = N3.frac (1063372146661345883156) (9456857678628242885475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9456857678628242885475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9456857678628242885475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1063372146661345883156 : Int) * 9456857678628242885475 = (1063372146661345883156 : Int) * 9456857678628242885475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH5)) = q11EdgeS005G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 4 1 q11EdgeS005G027082P06LogH5 q11EdgeS005G027082P06LogH4 q11EdgeS005G027082P06LogH5_exact hBridge32
theorem q11EdgeS005G027082P06LogH3_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 3 3 = q11EdgeS005G027082P06LogH3 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH3 = N3.frac (101531621256353190804567415957977102304567) (702609539929079362023464222043490098498125) := by simp only [q11EdgeS005G027082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH4 = N3.frac (1063372146661345883156) (9456857678628242885475) := by simp only [q11EdgeS005G027082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9456857678628242885475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (100372791418439908860494888863355728356875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (1063372146661345883156 : Int) * (100372791418439908860494888863355728356875 : Int) = (165547119701897420581789584945910563956 : Int) * 95523814935638817025 * 9456857678628242885475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH4) = N3.frac (165547119701897420581789584945910563956) (100372791418439908860494888863355728356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100372791418439908860494888863355728356875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (702609539929079362023464222043490098498125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 100372791418439908860494888863355728356875 + (165547119701897420581789584945910563956 : Int) * 7) * (702609539929079362023464222043490098498125 : Int) = (101531621256353190804567415957977102304567 : Int) * 7 * 100372791418439908860494888863355728356875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH4)) = N3.frac (101531621256353190804567415957977102304567) (702609539929079362023464222043490098498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (702609539929079362023464222043490098498125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (702609539929079362023464222043490098498125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (101531621256353190804567415957977102304567 : Int) * 702609539929079362023464222043490098498125 = (101531621256353190804567415957977102304567 : Int) * 702609539929079362023464222043490098498125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH4)) = q11EdgeS005G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 3 2 q11EdgeS005G027082P06LogH4 q11EdgeS005G027082P06LogH3 q11EdgeS005G027082P06LogH4_exact hBridge32
theorem q11EdgeS005G027082P06LogH2_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 2 4 = q11EdgeS005G027082P06LogH2 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH2 = N3.frac (13565447872872744971303892224957448586472200988477999172092128) (67115943664199708938891376663112823084959575709836404180578125) := by simp only [q11EdgeS005G027082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH3 = N3.frac (101531621256353190804567415957977102304567) (702609539929079362023464222043490098498125) := by simp only [q11EdgeS005G027082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (702609539929079362023464222043490098498125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (101531621256353190804567415957977102304567 : Int) * (67115943664199708938891376663112823084959575709836404180578125 : Int) = (142259140032803183525616892334883969480285846510718335976503 : Int) * 95523814935638817025 * 702609539929079362023464222043490098498125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH3) = N3.frac (142259140032803183525616892334883969480285846510718335976503) (67115943664199708938891376663112823084959575709836404180578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67115943664199708938891376663112823084959575709836404180578125 + (142259140032803183525616892334883969480285846510718335976503 : Int) * 5) * (67115943664199708938891376663112823084959575709836404180578125 : Int) = (13565447872872744971303892224957448586472200988477999172092128 : Int) * 5 * 67115943664199708938891376663112823084959575709836404180578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH3)) = N3.frac (13565447872872744971303892224957448586472200988477999172092128) (67115943664199708938891376663112823084959575709836404180578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13565447872872744971303892224957448586472200988477999172092128 : Int) * 67115943664199708938891376663112823084959575709836404180578125 = (13565447872872744971303892224957448586472200988477999172092128 : Int) * 67115943664199708938891376663112823084959575709836404180578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH3)) = q11EdgeS005G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 2 3 q11EdgeS005G027082P06LogH3 q11EdgeS005G027082P06LogH2 q11EdgeS005G027082P06LogH3_exact hBridge32
theorem q11EdgeS005G027082P06LogH1_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 1 5 = q11EdgeS005G027082P06LogH1 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH1 = N3.frac (6468191905675911724843939773066357940887879311801027428645139259346095629516486381) (19233512945429320767063470236514326948293475358835057391414875266293894066777734375) := by simp only [q11EdgeS005G027082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH2 = N3.frac (13565447872872744971303892224957448586472200988477999172092128) (67115943664199708938891376663112823084959575709836404180578125) := by simp only [q11EdgeS005G027082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67115943664199708938891376663112823084959575709836404180578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6411170981809773589021156745504775649431158452945019130471625088764631355592578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (13565447872872744971303892224957448586472200988477999172092128 : Int) * (6411170981809773589021156745504775649431158452945019130471625088764631355592578125 : Int) = (19006974622046045274261009187194097152240286285336099391171390193821424641302752 : Int) * 95523814935638817025 * 67115943664199708938891376663112823084959575709836404180578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH2) = N3.frac (19006974622046045274261009187194097152240286285336099391171390193821424641302752) (6411170981809773589021156745504775649431158452945019130471625088764631355592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6411170981809773589021156745504775649431158452945019130471625088764631355592578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19233512945429320767063470236514326948293475358835057391414875266293894066777734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6411170981809773589021156745504775649431158452945019130471625088764631355592578125 + (19006974622046045274261009187194097152240286285336099391171390193821424641302752 : Int) * 3) * (19233512945429320767063470236514326948293475358835057391414875266293894066777734375 : Int) = (6468191905675911724843939773066357940887879311801027428645139259346095629516486381 : Int) * 3 * 6411170981809773589021156745504775649431158452945019130471625088764631355592578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH2)) = N3.frac (6468191905675911724843939773066357940887879311801027428645139259346095629516486381) (19233512945429320767063470236514326948293475358835057391414875266293894066777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19233512945429320767063470236514326948293475358835057391414875266293894066777734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19233512945429320767063470236514326948293475358835057391414875266293894066777734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6468191905675911724843939773066357940887879311801027428645139259346095629516486381 : Int) * 19233512945429320767063470236514326948293475358835057391414875266293894066777734375 = (6468191905675911724843939773066357940887879311801027428645139259346095629516486381 : Int) * 19233512945429320767063470236514326948293475358835057391414875266293894066777734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH2)) = q11EdgeS005G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 1 4 q11EdgeS005G027082P06LogH2 q11EdgeS005G027082P06LogH1 q11EdgeS005G027082P06LogH2_exact hBridge32
theorem q11EdgeS005G027082P06LogH0_exact : hsum (q11EdgeS005G027082P06LogY ^ 2) 0 6 = q11EdgeS005G027082P06LogH0 := by
  have hBridge1 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge8 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P06LogH0 = N3.frac (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668) (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125) := by simp only [q11EdgeS005G027082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P06LogH1 = N3.frac (6468191905675911724843939773066357940887879311801027428645139259346095629516486381) (19233512945429320767063470236514326948293475358835057391414875266293894066777734375) := by simp only [q11EdgeS005G027082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19233512945429320767063470236514326948293475358835057391414875266293894066777734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1401131374368766209 : Int) * (6468191905675911724843939773066357940887879311801027428645139259346095629516486381 : Int) * (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) = (3020928871493539733957963606399688360543348747796072441190548258678474440621985674303693559907166543 : Int) * 95523814935638817025 * 19233512945429320767063470236514326948293475358835057391414875266293894066777734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH1) = N3.frac (3020928871493539733957963606399688360543348747796072441190548258678474440621985674303693559907166543) (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 + (3020928871493539733957963606399688360543348747796072441190548258678474440621985674303693559907166543 : Int) * 1) * (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) = (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668 : Int) * 1 * 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH1)) = N3.frac (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668) (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668 : Int) * 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 = (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668 : Int) * 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P06LogY ^ 2) * q11EdgeS005G027082P06LogH1)) = q11EdgeS005G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 0 5 q11EdgeS005G027082P06LogH1 q11EdgeS005G027082P06LogH0 q11EdgeS005G027082P06LogH1_exact hBridge32
theorem q11EdgeS005G027082P06LogP0_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P06LogP0 := by
  have hBridge1 : q11EdgeS005G027082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P06LogP1_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P06LogP1 := by
  have hBridge1 : q11EdgeS005G027082P06LogP1 = N3.frac (1401131374368766209) (95523814935638817025) := by simp only [q11EdgeS005G027082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1401131374368766209 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 1 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP0 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1401131374368766209 : Int) * 95523814935638817025 = (1401131374368766209 : Int) * 95523814935638817025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP0 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 0 q11EdgeS005G027082P06LogP0 q11EdgeS005G027082P06LogP1 q11EdgeS005G027082P06LogP0_exact hBridge19
theorem q11EdgeS005G027082P06LogP2_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P06LogP2 := by
  have hBridge1 : q11EdgeS005G027082P06LogP2 = N3.frac (1963169128240507686337870848900231681) (9124799219858173532772262623941429850625) := by simp only [q11EdgeS005G027082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP1 = N3.frac (1401131374368766209) (95523814935638817025) := by simp only [q11EdgeS005G027082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9124799219858173532772262623941429850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1401131374368766209 : Int) * (1401131374368766209 : Int) * (9124799219858173532772262623941429850625 : Int) = (1963169128240507686337870848900231681 : Int) * 95523814935638817025 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP1 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (1963169128240507686337870848900231681) (9124799219858173532772262623941429850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9124799219858173532772262623941429850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9124799219858173532772262623941429850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1963169128240507686337870848900231681 : Int) * 9124799219858173532772262623941429850625 = (1963169128240507686337870848900231681 : Int) * 9124799219858173532772262623941429850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP1 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 1 q11EdgeS005G027082P06LogP1 q11EdgeS005G027082P06LogP2 q11EdgeS005G027082P06LogP1_exact hBridge19
theorem q11EdgeS005G027082P06LogP3_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P06LogP3 := by
  have hBridge1 : q11EdgeS005G027082P06LogP3 = N3.frac (2750657858769955174063228870480305730198409950224067329) (871635632002593622583004891728737962142332152075797456890625) := by simp only [q11EdgeS005G027082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP2 = N3.frac (1963169128240507686337870848900231681) (9124799219858173532772262623941429850625) := by simp only [q11EdgeS005G027082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (9124799219858173532772262623941429850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (871635632002593622583004891728737962142332152075797456890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1963169128240507686337870848900231681 : Int) * (1401131374368766209 : Int) * (871635632002593622583004891728737962142332152075797456890625 : Int) = (2750657858769955174063228870480305730198409950224067329 : Int) * 9124799219858173532772262623941429850625 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP2 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (2750657858769955174063228870480305730198409950224067329) (871635632002593622583004891728737962142332152075797456890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (871635632002593622583004891728737962142332152075797456890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (871635632002593622583004891728737962142332152075797456890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2750657858769955174063228870480305730198409950224067329 : Int) * 871635632002593622583004891728737962142332152075797456890625 = (2750657858769955174063228870480305730198409950224067329 : Int) * 871635632002593622583004891728737962142332152075797456890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP2 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 2 q11EdgeS005G027082P06LogP2 q11EdgeS005G027082P06LogP3 q11EdgeS005G027082P06LogP2_exact hBridge19
theorem q11EdgeS005G027082P06LogP4_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P06LogP4 := by
  have hBridge1 : q11EdgeS005G027082P06LogP4 = N3.frac (3854033026076594913788274802811770844559345779458963519722288055476085761) (83261960802724332324950087603958125317287772116169079616514611542397809812890625) := by simp only [q11EdgeS005G027082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP3 = N3.frac (2750657858769955174063228870480305730198409950224067329) (871635632002593622583004891728737962142332152075797456890625) := by simp only [q11EdgeS005G027082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (871635632002593622583004891728737962142332152075797456890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83261960802724332324950087603958125317287772116169079616514611542397809812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2750657858769955174063228870480305730198409950224067329 : Int) * (1401131374368766209 : Int) * (83261960802724332324950087603958125317287772116169079616514611542397809812890625 : Int) = (3854033026076594913788274802811770844559345779458963519722288055476085761 : Int) * 871635632002593622583004891728737962142332152075797456890625 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP3 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (3854033026076594913788274802811770844559345779458963519722288055476085761) (83261960802724332324950087603958125317287772116169079616514611542397809812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83261960802724332324950087603958125317287772116169079616514611542397809812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (83261960802724332324950087603958125317287772116169079616514611542397809812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3854033026076594913788274802811770844559345779458963519722288055476085761 : Int) * 83261960802724332324950087603958125317287772116169079616514611542397809812890625 = (3854033026076594913788274802811770844559345779458963519722288055476085761 : Int) * 83261960802724332324950087603958125317287772116169079616514611542397809812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP3 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 3 q11EdgeS005G027082P06LogP3 q11EdgeS005G027082P06LogP4 q11EdgeS005G027082P06LogP3_exact hBridge19
theorem q11EdgeS005G027082P06LogP5_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P06LogP5 := by
  have hBridge1 : q11EdgeS005G027082P06LogP5 = N3.frac (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049) (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625) := by simp only [q11EdgeS005G027082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP4 = N3.frac (3854033026076594913788274802811770844559345779458963519722288055476085761) (83261960802724332324950087603958125317287772116169079616514611542397809812890625) := by simp only [q11EdgeS005G027082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (83261960802724332324950087603958125317287772116169079616514611542397809812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3854033026076594913788274802811770844559345779458963519722288055476085761 : Int) * (1401131374368766209 : Int) * (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 : Int) = (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049 : Int) * 83261960802724332324950087603958125317287772116169079616514611542397809812890625 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP4 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049) (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049 : Int) * 7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 = (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049 : Int) * 7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP4 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 4 q11EdgeS005G027082P06LogP4 q11EdgeS005G027082P06LogP5 q11EdgeS005G027082P06LogP4_exact hBridge19
theorem q11EdgeS005G027082P06LogP6_exact : (q11EdgeS005G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P06LogP6 := by
  have hBridge1 : q11EdgeS005G027082P06LogP6 = N3.frac (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241) (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625) := by simp only [q11EdgeS005G027082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P06LogP5 = N3.frac (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049) (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625) := by simp only [q11EdgeS005G027082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge10 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge9.trans hBridge8
  have hInt11 : (7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5400006590689314409184641069539619474493695851439316751615597609830281165475663450242850049 : Int) * (1401131374368766209 : Int) * (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 : Int) = (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241 : Int) * 7953500134897852322925633421263469484534785207603155438109351608537033295730436270127670970712890625 * 95523814935638817025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P06LogP5 * (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241) (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241 : Int) * 759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 = (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241 : Int) * 759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P06LogP5 * (q11EdgeS005G027082P06LogY ^ 2)) = q11EdgeS005G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06LogY ^ 2) 5 q11EdgeS005G027082P06LogP5 q11EdgeS005G027082P06LogP6 q11EdgeS005G027082P06LogP5_exact hBridge19
def q11EdgeS005G027082P06LogPositive : QI := ⟨((267639637743 : Rat) / 1099511627776), ((133819818875 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P06LogPositive_exact : logPos q11EdgeS005G027082P06LogArgument q11EdgeS005G027082P06LogK = q11EdgeS005G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P06LogArgument q11EdgeS005G027082P06LogK q11EdgeS005G027082P06LogDown q11EdgeS005G027082P06LogUp q11EdgeS005G027082P06LogY q11EdgeS005G027082P06LogH0 q11EdgeS005G027082P06LogP6 q11EdgeS005G027082P06LogPositive
    q11EdgeS005G027082P06LogDown_exact q11EdgeS005G027082P06LogUp_exact q11EdgeS005G027082P06LogY_exact q11EdgeS005G027082P06LogH0_exact q11EdgeS005G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06LogDown = N3.frac (5478661249) (4294967296) := by simp only [q11EdgeS005G027082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P06LogUp = N3.frac (1402537279745) (1099511627776) := by simp only [q11EdgeS005G027082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P06LogY = N3.frac (1183693953) (9773628545) := by simp only [q11EdgeS005G027082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P06LogH0 = N3.frac (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668) (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125) := by simp only [q11EdgeS005G027082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P06LogP6 = N3.frac (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241) (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625) := by simp only [q11EdgeS005G027082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (4294967296 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 4294967296 < (5478661249 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (9773628545 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 9773628545 ≤ (1183693953 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G027082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1183693953 : Int) * (615440439258628168599231737043686838669721809733239041175610622116030038211865578474134358304799744668 : Int) * (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) = (728493126382101966246375087584298207759036270373451596143088304481312820597744218088679806834926788639455592604 : Int) * 9773628545 * 612419510387134628865273773437287150309178460985442968734420073857351563771243592799830664744892578125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0) = N3.frac (728493126382101966246375087584298207759036270373451596143088304481312820597744218088679806834926788639455592604) (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (728493126382101966246375087584298207759036270373451596143088304481312820597744218088679806834926788639455592604 : Int) * (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) = (1456986252764203932492750175168596415518072540746903192286176608962625641195488436177359613669853577278911185208 : Int) * 1 * 5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) = N3.frac (1456986252764203932492750175168596415518072540746903192286176608962625641195488436177359613669853577278911185208) (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7425501336776841955341480896059512712746364284159935899736696457968616789590454851975843733124611999604724038278048352574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1183693953 : Int) * (7566118656012914664282387532944971449974340871576882171346683030936096312035811612396907215137253267925194241 : Int) * (7425501336776841955341480896059512712746364284159935899736696457968616789590454851975843733124611999604724038278048352574462890625 : Int) = (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 9773628545 * 759748674976560811718620609400243245355132768058348169987331604484321722254531912126791773128985024221086155293212890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) = N3.frac (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673) (7425501336776841955341480896059512712746364284159935899736696457968616789590454851975843733124611999604724038278048352574462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (9773628545 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1183693953 : Int) * (1183693953 : Int) * (95523814935638817025 : Int) = (1401131374368766209 : Int) * 9773628545 * 9773628545 := by decide +kernel
  have hBridge36 : (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) = N3.frac (1401131374368766209) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G027082P06LogY ^ 2) = (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogY) := pow_two q11EdgeS005G027082P06LogY
  have hBridge38 : (q11EdgeS005G027082P06LogY ^ 2) = N3.frac (1401131374368766209) (95523814935638817025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 95523814935638817025 - (1401131374368766209 : Int) * 1) * (95523814935638817025 : Int) = (94122683561270050816 : Int) * 1 * 95523814935638817025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2)) = N3.frac (94122683561270050816) (95523814935638817025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7425501336776841955341480896059512712746364284159935899736696457968616789590454851975843733124611999604724038278048352574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (95523814935638817025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7316585011561132858983374349026921488855477835648045390483330021682280709076755587255402724631115053868131426660830412800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (94122683561270050816 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 95523814935638817025 * (7316585011561132858983374349026921488855477835648045390483330021682280709076755587255402724631115053868131426660830412800000000000 : Int) = (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 7425501336776841955341480896059512712746364284159935899736696457968616789590454851975843733124611999604724038278048352574462890625 * (94122683561270050816 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))) = N3.frac (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673) (7316585011561132858983374349026921488855477835648045390483330021682280709076755587255402724631115053868131426660830412800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7316585011561132858983374349026921488855477835648045390483330021682280709076755587255402724631115053868131426660830412800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * (3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 : Int) = (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 1 * 7316585011561132858983374349026921488855477835648045390483330021682280709076755587255402724631115053868131426660830412800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2)))) = N3.frac (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673) (3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G027082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G027082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G027082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1402537279745 : Int) * 4294967296 - (5478661249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := by decide +kernel
  have hBridge70 : (q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1402537279744 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5478661249 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 4294967296 * (1402537279744 : Int) = (1 : Int) * 1099511627776 * (5478661249 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) / q11EdgeS005G027082P06LogDown) = N3.frac (1) (1402537279744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1456986252764203932492750175168596415518072540746903192286176608962625641195488436177359613669853577278911185208 : Int) * 3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 - (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125) * (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Int) = (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043 : Int) * 5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 * 3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) = N3.frac (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043) (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G027082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043 : Int) * 1 + (0 : Int) * 281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000) * (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Int) = (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043 : Int) * 281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogK : Rat) * L2.lo)) = N3.frac (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043) (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1456986252764203932492750175168596415518072540746903192286176608962625641195488436177359613669853577278911185208 : Int) * 3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 + (8955968900802974178016087207149550987092269294846305000816578570326769133982391325041398906460036758272541279422124673 : Int) * 5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125) * (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) = (13713545602342500782327034421499567377111586488096158778203476254662488970054847623369701652171347349541865129787470834787595472937 : Int) * 5985560808234623009435620711306532459623492181786494228692270557873219501775014228736781456117007244521142578125 * 3658292505780566429491687174513460744427738917824022695241665010841140354538377793627701362315557526934065713330415206400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) = N3.frac (13713545602342500782327034421499567377111586488096158778203476254662488970054847623369701652171347349541865129787470834787595472937) (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1402537279744 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((13713545602342500782327034421499567377111586488096158778203476254662488970054847623369701652171347349541865129787470834787595472937 : Int) * 1402537279744 + (1 : Int) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000) * (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) = (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937 : Int) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 * 1402537279744 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) / q11EdgeS005G027082P06LogDown)) = N3.frac (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937) (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G027082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937 : Int) * 1 + (0 : Int) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000) * (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Int) = (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937 : Int) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) / q11EdgeS005G027082P06LogDown)) + ((q11EdgeS005G027082P06LogK : Rat) * L2.hi)) = N3.frac (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937) (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 : Nat) := by decide +kernel
  have hInt113 : (267639637743 : Int) * 281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 ≤ (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (68567728010333284700911514084083359455656901588468584419611050303186691750443915670215219996800361316114479988163382816906970165043 : Int) * 1099511627776 < ((267639637743 : Int)+1) * 281688522945103615070859912437536477320935896672449747533608205834767807299455090109333004898297929573923059926441970892800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogK : Rat) * L2.lo))) = N3.frac (267639637743) 1099511627776 := root129_rdn_cert (267639637743 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 : Nat) := by decide +kernel
  have hInt117 : ((267639637750 : Int)-1) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 < (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (13713545602382669200951389161062715955818651823010604621006733566485498418326799425048378371018783505395492950513429245027595472937 : Int) * 1099511627776 ≤ (267639637750 : Int) * 56337704589020723014171982487507295464187179334489949506721641166953561459891018021866600979659585914784611985288394178560000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) / q11EdgeS005G027082P06LogDown)) + ((q11EdgeS005G027082P06LogK : Rat) * L2.hi))) = N3.frac (267639637750) 1099511627776 := root129_rup_cert (267639637750 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G027082P06LogPositive.lo = N3.frac (267639637743) (1099511627776) := by simp only [q11EdgeS005G027082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G027082P06LogPositive.hi = N3.frac (133819818875) (549755813888) := by simp only [q11EdgeS005G027082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (267639637743 : Int) * 1099511627776 = (267639637743 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogK : Rat) * L2.lo))) = q11EdgeS005G027082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (267639637750 : Int) * 549755813888 = (133819818875 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P06LogY * q11EdgeS005G027082P06LogP6) / ((1 : Rat) - (q11EdgeS005G027082P06LogY ^ 2))))) + ((q11EdgeS005G027082P06LogUp - q11EdgeS005G027082P06LogDown) / q11EdgeS005G027082P06LogDown)) + ((q11EdgeS005G027082P06LogK : Rat) * L2.hi))) = q11EdgeS005G027082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G027082P06LogValue : QI := ⟨((267639637743 : Rat) / 1099511627776), ((133819818875 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P06LogValue_exact : logI q11EdgeS005G027082P06LogArgument = q11EdgeS005G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P06LogArgument q11EdgeS005G027082P06LogK q11EdgeS005G027082P06LogPositive q11EdgeS005G027082P06LogValue q11EdgeS005G027082P06LogK_exact q11EdgeS005G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06LogArgument = N3.frac (239592169340079451601223141663140702731630321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (239592169340079451601223141663140702731630321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P06LogPositive.lo = N3.frac (267639637743) (1099511627776) := by simp only [q11EdgeS005G027082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P06LogPositive.hi = N3.frac (133819818875) (549755813888) := by simp only [q11EdgeS005G027082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P06LogValue.lo = N3.frac (267639637743) (1099511627776) := by simp only [q11EdgeS005G027082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P06LogValue.hi = N3.frac (133819818875) (549755813888) := by simp only [q11EdgeS005G027082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (267639637743 : Int) * 1099511627776 = (267639637743 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P06LogPositive.lo = q11EdgeS005G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (133819818875 : Int) * 549755813888 = (133819818875 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P06LogPositive.hi = q11EdgeS005G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P06AtanMagnitude : Rat := ((12567740144532354249639 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P06AtanReduced : Rat := ((9035711206075000000000 : Rat) / 12567740144532354249639)
def q11EdgeS005G027082P06AtanRatio : Rat := ((-1560375609297062748917 : Rat) / 77378094196354416998556)
def q11EdgeS005G027082P06AtanDown : Rat := ((-22172310445 : Rat) / 1099511627776)
def q11EdgeS005G027082P06AtanUp : Rat := ((-5543077611 : Rat) / 274877906944)
def q11EdgeS005G027082P06AtanIndex : Nat := 3
theorem q11EdgeS005G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P06AtanArgument = q11EdgeS005G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P06AtanArgument = N3.frac (-12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-12567740144532354249639 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P06AtanArgument) = N3.frac (12567740144532354249639) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-12567740144532354249639) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082P06AtanMagnitude = N3.frac (12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12567740144532354249639 : Int) * 9035711206075000000000 = (12567740144532354249639 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P06AtanArgument) = q11EdgeS005G027082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P06AtanMagnitude = q11EdgeS005G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P06AtanMagnitude = N3.frac (12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (12567740144532354249639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (12567740144532354249639 : Int) = (9035711206075000000000 : Int) * 1 * (12567740144532354249639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082P06AtanMagnitude) = N3.frac (9035711206075000000000) (12567740144532354249639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082P06AtanReduced = N3.frac (9035711206075000000000) (12567740144532354249639) := by simp only [q11EdgeS005G027082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 12567740144532354249639 = (9035711206075000000000 : Int) * 12567740144532354249639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082P06AtanMagnitude) = q11EdgeS005G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082P06AtanIndex_exact : atIdx q11EdgeS005G027082P06AtanReduced = q11EdgeS005G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P06AtanReduced = N3.frac (9035711206075000000000) (12567740144532354249639) := by simp only [q11EdgeS005G027082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12567740144532354249639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12567740144532354249639 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (12567740144532354249639 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 12567740144532354249639 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (12567740144532354249639 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 12567740144532354249639 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P06AtanIndex]
theorem q11EdgeS005G027082P06AtanRatio_exact : (q11EdgeS005G027082P06AtanReduced - (q11EdgeS005G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P06AtanReduced * ((q11EdgeS005G027082P06AtanIndex : Rat) / 4)) = q11EdgeS005G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P06AtanReduced = N3.frac (9035711206075000000000) (12567740144532354249639) := by simp only [q11EdgeS005G027082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50270960578129416998556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (3 : Int) * 12567740144532354249639) * (50270960578129416998556 : Int) = (-1560375609297062748917 : Int) * 12567740144532354249639 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P06AtanReduced - ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1560375609297062748917) (50270960578129416998556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12567740144532354249639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4189246714844118083213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (3 : Int) * (4189246714844118083213 : Int) = (2258927801518750000000 : Int) * 12567740144532354249639 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P06AtanReduced * ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2258927801518750000000) (4189246714844118083213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4189246714844118083213 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4189246714844118083213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4189246714844118083213 + (2258927801518750000000 : Int) * 1) * (4189246714844118083213 : Int) = (6448174516362868083213 : Int) * 1 * 4189246714844118083213 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P06AtanReduced * ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6448174516362868083213) (4189246714844118083213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50270960578129416998556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4189246714844118083213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77378094196354416998556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6448174516362868083213 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1560375609297062748917 : Int) * 4189246714844118083213 * (77378094196354416998556 : Int) = (-1560375609297062748917 : Int) * 50270960578129416998556 * (6448174516362868083213 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P06AtanReduced - ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P06AtanReduced * ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1560375609297062748917) (77378094196354416998556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P06AtanRatio = N3.frac (-1560375609297062748917) (77378094196354416998556) := by simp only [q11EdgeS005G027082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (77378094196354416998556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (77378094196354416998556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1560375609297062748917 : Int) * 77378094196354416998556 = (-1560375609297062748917 : Int) * 77378094196354416998556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P06AtanReduced - ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P06AtanReduced * ((q11EdgeS005G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P06AtanDown_exact : rdn q11EdgeS005G027082P06AtanRatio = q11EdgeS005G027082P06AtanDown := by
  have hBridge1 : q11EdgeS005G027082P06AtanRatio = N3.frac (-1560375609297062748917) (77378094196354416998556) := by simp only [q11EdgeS005G027082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77378094196354416998556 : Nat) := by decide +kernel
  have hInt3 : (-22172310445 : Int) * 77378094196354416998556 ≤ (-1560375609297062748917 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1560375609297062748917 : Int) * 1099511627776 < ((-22172310445 : Int)+1) * 77378094196354416998556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P06AtanRatio) = N3.frac (-22172310445) 1099511627776 := root129_rdn_cert (-22172310445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22172310445 : Int) * 1099511627776 = (-22172310445 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P06AtanRatio) = q11EdgeS005G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P06AtanUp_exact : rup q11EdgeS005G027082P06AtanRatio = q11EdgeS005G027082P06AtanUp := by
  have hBridge1 : q11EdgeS005G027082P06AtanRatio = N3.frac (-1560375609297062748917) (77378094196354416998556) := by simp only [q11EdgeS005G027082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77378094196354416998556 : Nat) := by decide +kernel
  have hInt3 : ((-22172310444 : Int)-1) * 77378094196354416998556 < (-1560375609297062748917 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1560375609297062748917 : Int) * 1099511627776 ≤ (-22172310444 : Int) * 77378094196354416998556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P06AtanRatio) = N3.frac (-22172310444) 1099511627776 := root129_rup_cert (-22172310444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P06AtanUp = N3.frac (-5543077611) (274877906944) := by simp only [q11EdgeS005G027082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22172310444 : Int) * 274877906944 = (-5543077611 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P06AtanRatio) = q11EdgeS005G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P06AtanH0 : Rat := ((1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G027082P06AtanH1 : Rat := ((493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G027082P06AtanH2 : Rat := ((1224069475398620981346199690275845593547326715517861097156803826025431844893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G027082P06AtanH3 : Rat := ((144642914554288286329182365029460122205383257009199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G027082P06AtanH4 : Rat := ((13293759513606695816885711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P06AtanP1 : Rat := ((491611350469456098025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082P06AtanP2 : Rat := ((241681719910402392451994195472858408900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082P06AtanP3 : Rat := ((118813476708933756389663136396713717895125500529547342483765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082P06AtanP4 : Rat := ((58410053738850192207853680462119733874926386170792717573632738611780672221125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082P06AtanP5 : Rat := ((28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082P06AtanP6 : Rat := ((14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082P06AtanH6_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 6 0 = q11EdgeS005G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P06AtanH5_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 5 1 = q11EdgeS005G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-491611350469456098025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH6)) = q11EdgeS005G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 5 0 q11EdgeS005G027082P06AtanH6 q11EdgeS005G027082P06AtanH5 q11EdgeS005G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44ab62d7283e43a6 : q11EdgeS005G027082P06AtanH4 = N3.frac (13293759513606695816885711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanH4_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 4 2 = q11EdgeS005G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH4 = N3.frac (13293759513606695816885711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44ab62d7283e43a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-491611350469456098025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-491611350469456098025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH5) = N3.frac (-491611350469456098025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-491611350469456098025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293759513606695816885711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH5)) = N3.frac (13293759513606695816885711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293759513606695816885711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293759513606695816885711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH5)) = q11EdgeS005G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 4 1 q11EdgeS005G027082P06AtanH5 q11EdgeS005G027082P06AtanH4 q11EdgeS005G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a13ae55030cb6adb : q11EdgeS005G027082P06AtanH3 = N3.frac (144642914554288286329182365029460122205383257009199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanH3_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 3 3 = q11EdgeS005G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH3 = N3.frac (144642914554288286329182365029460122205383257009199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a13ae55030cb6adb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH4 = N3.frac (13293759513606695816885711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44ab62d7283e43a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-491611350469456098025 : Int) * (13293759513606695816885711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6535363067300367568919058493128105793437820775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH4) = N3.frac (-6535363067300367568919058493128105793437820775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6535363067300367568919058493128105793437820775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144642914554288286329182365029460122205383257009199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH4)) = N3.frac (144642914554288286329182365029460122205383257009199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144642914554288286329182365029460122205383257009199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144642914554288286329182365029460122205383257009199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH4)) = q11EdgeS005G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 3 2 q11EdgeS005G027082P06AtanH4 q11EdgeS005G027082P06AtanH3 q11EdgeS005G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10302b7d1086fc0c : q11EdgeS005G027082P06AtanH2 = N3.frac (1224069475398620981346199690275845593547326715517861097156803826025431844893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanH2_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 2 4 = q11EdgeS005G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH2 = N3.frac (1224069475398620981346199690275845593547326715517861097156803826025431844893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10302b7d1086fc0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH3 = N3.frac (144642914554288286329182365029460122205383257009199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a13ae55030cb6adb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-491611350469456098025 : Int) * (144642914554288286329182365029460122205383257009199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-71108098559871811005095547799387584223925003388568164293854294070731975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH3) = N3.frac (-71108098559871811005095547799387584223925003388568164293854294070731975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-71108098559871811005095547799387584223925003388568164293854294070731975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224069475398620981346199690275845593547326715517861097156803826025431844893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH3)) = N3.frac (1224069475398620981346199690275845593547326715517861097156803826025431844893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224069475398620981346199690275845593547326715517861097156803826025431844893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224069475398620981346199690275845593547326715517861097156803826025431844893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH3)) = q11EdgeS005G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 2 3 q11EdgeS005G027082P06AtanH3 q11EdgeS005G027082P06AtanH2 q11EdgeS005G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df992eaf217ba140 : q11EdgeS005G027082P06AtanH1 = N3.frac (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanH1_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 1 5 = q11EdgeS005G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH1 = N3.frac (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df992eaf217ba140
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH2 = N3.frac (1224069475398620981346199690275845593547326715517861097156803826025431844893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10302b7d1086fc0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-491611350469456098025 : Int) * (1224069475398620981346199690275845593547326715517861097156803826025431844893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-120353289573830945682015076894954708578942916752183952224518355692541245869425702773808960727265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH2) = N3.frac (-120353289573830945682015076894954708578942916752183952224518355692541245869425702773808960727265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-120353289573830945682015076894954708578942916752183952224518355692541245869425702773808960727265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH2)) = N3.frac (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH2)) = q11EdgeS005G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 1 4 q11EdgeS005G027082P06AtanH2 q11EdgeS005G027082P06AtanH1 q11EdgeS005G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8cc9fcf8c702ec8 : q11EdgeS005G027082P06AtanH0 = N3.frac (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanH0_exact : hsum (-q11EdgeS005G027082P06AtanDown ^ 2) 0 6 = q11EdgeS005G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge8 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (-491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P06AtanH0 = N3.frac (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8cc9fcf8c702ec8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P06AtanH1 = N3.frac (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df992eaf217ba140
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-491611350469456098025 : Int) * (493292652008156398087567999048271583764645801747634605905542093051240215409458541352530433121621791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-242508266830389221471120005349047753556234096203624565950583788708620234197961414196433196644372245956267636262672062775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH1) = N3.frac (-242508266830389221471120005349047753556234096203624565950583788708620234197961414196433196644372245956267636262672062775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-242508266830389221471120005349047753556234096203624565950583788708620234197961414196433196644372245956267636262672062775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH1)) = N3.frac (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P06AtanDown ^ 2)) * q11EdgeS005G027082P06AtanH1)) = q11EdgeS005G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P06AtanDown ^ 2) 0 5 q11EdgeS005G027082P06AtanH1 q11EdgeS005G027082P06AtanH0 q11EdgeS005G027082P06AtanH1_exact hBridge33
theorem q11EdgeS005G027082P06AtanP0_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c2862d5a655e6f3 : q11EdgeS005G027082P06AtanP1 = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP1_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP1 = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c2862d5a655e6f3
  have hBridge2 : q11EdgeS005G027082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP0 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (491611350469456098025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (491611350469456098025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP0 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 0 q11EdgeS005G027082P06AtanP0 q11EdgeS005G027082P06AtanP1 q11EdgeS005G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa8861ee96837431 : q11EdgeS005G027082P06AtanP2 = N3.frac (241681719910402392451994195472858408900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP2_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP2 = N3.frac (241681719910402392451994195472858408900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa8861ee96837431
  have hBridge2 : q11EdgeS005G027082P06AtanP1 = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c2862d5a655e6f3
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (491611350469456098025 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (241681719910402392451994195472858408900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP1 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (241681719910402392451994195472858408900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241681719910402392451994195472858408900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (241681719910402392451994195472858408900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP1 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 1 q11EdgeS005G027082P06AtanP1 q11EdgeS005G027082P06AtanP2 q11EdgeS005G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5eb6e281420d8408 : q11EdgeS005G027082P06AtanP3 = N3.frac (118813476708933756389663136396713717895125500529547342483765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP3_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP3 = N3.frac (118813476708933756389663136396713717895125500529547342483765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5eb6e281420d8408
  have hBridge2 : q11EdgeS005G027082P06AtanP2 = N3.frac (241681719910402392451994195472858408900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa8861ee96837431
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241681719910402392451994195472858408900625 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (118813476708933756389663136396713717895125500529547342483765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP2 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (118813476708933756389663136396713717895125500529547342483765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118813476708933756389663136396713717895125500529547342483765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (118813476708933756389663136396713717895125500529547342483765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP2 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 2 q11EdgeS005G027082P06AtanP2 q11EdgeS005G027082P06AtanP3 q11EdgeS005G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc57b7eb84090a52 : q11EdgeS005G027082P06AtanP4 = N3.frac (58410053738850192207853680462119733874926386170792717573632738611780672221125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP4_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP4 = N3.frac (58410053738850192207853680462119733874926386170792717573632738611780672221125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc57b7eb84090a52
  have hBridge2 : q11EdgeS005G027082P06AtanP3 = N3.frac (118813476708933756389663136396713717895125500529547342483765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5eb6e281420d8408
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118813476708933756389663136396713717895125500529547342483765625 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58410053738850192207853680462119733874926386170792717573632738611780672221125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP3 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (58410053738850192207853680462119733874926386170792717573632738611780672221125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58410053738850192207853680462119733874926386170792717573632738611780672221125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58410053738850192207853680462119733874926386170792717573632738611780672221125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP3 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 3 q11EdgeS005G027082P06AtanP3 q11EdgeS005G027082P06AtanP4 q11EdgeS005G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b399cff504329b8 : q11EdgeS005G027082P06AtanP5 = N3.frac (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP5_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP5 = N3.frac (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b399cff504329b8
  have hBridge2 : q11EdgeS005G027082P06AtanP4 = N3.frac (58410053738850192207853680462119733874926386170792717573632738611780672221125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc57b7eb84090a52
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58410053738850192207853680462119733874926386170792717573632738611780672221125390625 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP4 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP4 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 4 q11EdgeS005G027082P06AtanP4 q11EdgeS005G027082P06AtanP5 q11EdgeS005G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f3f0c38036d2864 : q11EdgeS005G027082P06AtanP6 = N3.frac (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanP6_exact : (q11EdgeS005G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P06AtanP6 = N3.frac (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f3f0c38036d2864
  have hBridge2 : q11EdgeS005G027082P06AtanP5 = N3.frac (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b399cff504329b8
  have hBridge3 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22172310445 : Int) * (-22172310445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (491611350469456098025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P06AtanDown ^ 2) = (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanDown) := pow_two q11EdgeS005G027082P06AtanDown
  have hBridge10 : (q11EdgeS005G027082P06AtanDown ^ 2) = N3.frac (491611350469456098025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28715045399549646352733602038371554821775200941319093092396985446338093267616261482474629607066416015625 : Int) * (491611350469456098025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P06AtanP5 * (q11EdgeS005G027082P06AtanDown ^ 2)) = N3.frac (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P06AtanP5 * (q11EdgeS005G027082P06AtanDown ^ 2)) = q11EdgeS005G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P06AtanDown ^ 2) 5 q11EdgeS005G027082P06AtanP5 q11EdgeS005G027082P06AtanP6 q11EdgeS005G027082P06AtanP5_exact hBridge19
def q11EdgeS005G027082P06AtanSeries : QI := ⟨((-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505 : Rat) / (9009 * 2 ^ 520)), ((-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G027082P06AtanShifted : QI := ⟨((9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082P06AtanPositive : QI := ⟨((13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082P06AtanValue : QI := ⟨((-520870590143 : Rat) / 549755813888), ((-260435295071 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aa23f2417801d80b : q11EdgeS005G027082P06AtanSeries.lo = N3.frac (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c4b9bd87cb35c2 : q11EdgeS005G027082P06AtanSeries.hi = N3.frac (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanSeries_exact : atser q11EdgeS005G027082P06AtanRatio = q11EdgeS005G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P06AtanRatio q11EdgeS005G027082P06AtanDown q11EdgeS005G027082P06AtanUp q11EdgeS005G027082P06AtanH0 q11EdgeS005G027082P06AtanP6 q11EdgeS005G027082P06AtanSeries
    q11EdgeS005G027082P06AtanDown_exact q11EdgeS005G027082P06AtanUp_exact q11EdgeS005G027082P06AtanH0_exact q11EdgeS005G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06AtanDown = N3.frac (-22172310445) (1099511627776) := by simp only [q11EdgeS005G027082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P06AtanUp = N3.frac (-5543077611) (274877906944) := by simp only [q11EdgeS005G027082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P06AtanH0 = N3.frac (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8cc9fcf8c702ec8
  have hBridge7 : q11EdgeS005G027082P06AtanP6 = N3.frac (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f3f0c38036d2864
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-22172310445 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-22172310445 : Int) * (1789256657247397263410080866192738181156929880334448269825696350293960181823472986464147796626491144939124630540851340846793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-39671954070272251292571752307779896157216098569872087466368465517021152159858689243954367809165285376633761934897684183849603578652885 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) = N3.frac (-39671954070272251292571752307779896157216098569872087466368465517021152159858689243954367809165285376633761934897684183849603578652885) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082P06AtanDown) = N3.frac (22172310445) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22172310445) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22172310445 : Int) * (14116642247664344203373246357469581472769012383066110273550925190793042169629335879686006210480531853493565973466679931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) = N3.frac (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat)) = N3.frac (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-39671954070272251292571752307779896157216098569872087466368465517021152159858689243954367809165285376633761934897684183849603578652885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) - (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat))) = N3.frac (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-39671954070272251292571752307779896157216098569872087466368465517021152159858689243954367809165285376633761934897684183849603578652885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (312998574356216415834527834445281005058454856333391057943774985847234186730997985703575298820972364884370602573791860307787315673828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-623485844671531469368288374422125520671397708003090516894120082860996994321512512142862677005657791795127637843238067423214478044762360322055875551573043440255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) + (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat))) = N3.frac (-623485844671531469368288374422125520671397708003090516894120082860996994321512512142862677005657791795127637843238067423214478044762360322055875551573043440255) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5543077611 : Int) * 1099511627776 - (-22172310445 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082P06AtanUp - q11EdgeS005G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-623485844671531469368288374422125520671397708003090516894120082860996994321512512142862677005657791795127637843238067423214478044762360322055875551573043440255 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) + (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P06AtanUp - q11EdgeS005G027082P06AtanDown)) = N3.frac (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082P06AtanSeries.lo = N3.frac (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa23f2417801d80b
  have hBridge53 : q11EdgeS005G027082P06AtanSeries.hi = N3.frac (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c4b9bd87cb35c2
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) - (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat))) = q11EdgeS005G027082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082P06AtanDown * q11EdgeS005G027082P06AtanH0) + (((-q11EdgeS005G027082P06AtanDown) * q11EdgeS005G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P06AtanUp - q11EdgeS005G027082P06AtanDown)) = q11EdgeS005G027082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc171e56754c84ef : q11EdgeS005G027082P06AtanShifted.lo = N3.frac (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55a522594bec30c8 : q11EdgeS005G027082P06AtanShifted.hi = N3.frac (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanShifted_exact : atanS q11EdgeS005G027082P06AtanReduced = q11EdgeS005G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P06AtanReduced q11EdgeS005G027082P06AtanRatio q11EdgeS005G027082P06AtanIndex q11EdgeS005G027082P06AtanSeries q11EdgeS005G027082P06AtanShifted
    q11EdgeS005G027082P06AtanIndex_exact q11EdgeS005G027082P06AtanRatio_exact q11EdgeS005G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P06AtanSeries.lo = N3.frac (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa23f2417801d80b
  have hBridge9 : q11EdgeS005G027082P06AtanSeries.hi = N3.frac (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c4b9bd87cb35c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-623485844671531469368722190446183236623744363581631676367131101291875074327822584273246943588466955003312793207403935120944215699929635840442468771096969221505 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P06AtanSeries.lo) = N3.frac (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-623485844643407636678491600409608711228191072754601396226851357762906849272247538147835408533993954112628638675059186600741725779097269509161167389248675244671 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P06AtanSeries.hi) = N3.frac (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P06AtanShifted.lo = N3.frac (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc171e56754c84ef
  have hBridge21 : q11EdgeS005G027082P06AtanShifted.hi = N3.frac (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a522594bec30c8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P06AtanSeries.lo) = q11EdgeS005G027082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P06AtanSeries.hi) = q11EdgeS005G027082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_800550dafbe6f00c : q11EdgeS005G027082P06AtanPositive.lo = N3.frac (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e59ae8fbc0dbcac : q11EdgeS005G027082P06AtanPositive.hi = N3.frac (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P06AtanPositive_exact : atanP q11EdgeS005G027082P06AtanMagnitude = q11EdgeS005G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P06AtanMagnitude q11EdgeS005G027082P06AtanReduced q11EdgeS005G027082P06AtanShifted q11EdgeS005G027082P06AtanPositive
    q11EdgeS005G027082P06AtanReduced_exact q11EdgeS005G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06AtanMagnitude = N3.frac (12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (12567740144532354249639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082P06AtanShifted.lo = N3.frac (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc171e56754c84ef
  have hBridge24 : q11EdgeS005G027082P06AtanShifted.hi = N3.frac (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a522594bec30c8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9191114904472095789599189903728957146895622384115256032077497828865802068696058336219966698173350589934901871008895286578592525363550155095555876837721322153283062809948701301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P06AtanShifted.hi) = N3.frac (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9191114904458685301126655213302782574496154313619415761135062604886584661339704382487803834287429234412045051649256943452725768373358079434702721045106853770024367345605950859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P06AtanShifted.lo) = N3.frac (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082P06AtanPositive.lo = N3.frac (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_800550dafbe6f00c
  have hBridge46 : q11EdgeS005G027082P06AtanPositive.hi = N3.frac (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e59ae8fbc0dbcac
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P06AtanShifted.hi) = q11EdgeS005G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P06AtanShifted.lo) = q11EdgeS005G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082P06AtanValue_exact : atanI q11EdgeS005G027082P06AtanArgument = q11EdgeS005G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P06AtanArgument q11EdgeS005G027082P06AtanMagnitude q11EdgeS005G027082P06AtanPositive q11EdgeS005G027082P06AtanValue
    q11EdgeS005G027082P06AtanMagnitude_exact q11EdgeS005G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06AtanArgument = N3.frac (-12567740144532354249639) (9035711206075000000000) := by simp only [q11EdgeS005G027082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-12567740144532354249639 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P06AtanPositive.lo = N3.frac (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_800550dafbe6f00c
  have hBridge10 : q11EdgeS005G027082P06AtanPositive.hi = N3.frac (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e59ae8fbc0dbcac
  have hBridge11 : (-q11EdgeS005G027082P06AtanPositive.hi) = N3.frac (-13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1041741180286 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13544565276177560504327213136138851013678465260657469825081365401879096400436172420857591705984563589043009838920976813213824473424992668160767402375515780822387123960848318464 rfl
  have hInt14 : (-13970258074001811628920038354528956737700650565259310398658519042268037419566134699958747286841982399736990225003006327336934292429636987671706146594062794138504144149171782261 : Int) * 1099511627776 < ((-1041741180286 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1200422717090610549147199853221069367481398835743515519146120565709938285468684111614098424897471686843159229731617526647194658685948084847950950150828411177612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P06AtanPositive.hi)) = N3.frac (-1041741180286) 1099511627776 := root129_rdn_cert (-1041741180286 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P06AtanPositive.lo) = N3.frac (-13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1041741180284 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13544565373678719540043559827939113771423878038180513869246292886478688186315186213272084402967712423274690839381035470319900406404822699384002952531382292656981350771029180415 rfl
  have hInt19 : (-13970258073988401140373778724136441310033810429816670525810284497806815085488643316388639249526536761551774954988957807831636690096181940311547895140893621990201856922197310859 : Int) * 1099511627776 ≤ (-1041741180284 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1200422619589451513430853161420806609735986058220471474981193081110346499589670319199605727914322852611478229271558869541118725706118053624715399994961899343018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P06AtanPositive.lo)) = N3.frac (-1041741180284) 1099511627776 := root129_rup_cert (-1041741180284 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P06AtanValue.lo = N3.frac (-520870590143) (549755813888) := by simp only [q11EdgeS005G027082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P06AtanValue.hi = N3.frac (-260435295071) (274877906944) := by simp only [q11EdgeS005G027082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1041741180286 : Int) * 549755813888 = (-520870590143 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P06AtanPositive.hi)) = q11EdgeS005G027082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1041741180284 : Int) * 274877906944 = (-260435295071 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P06AtanPositive.lo)) = q11EdgeS005G027082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P06 : EV := ⟨⟨((198737059849 : Rat) / 1099511627776), ((198737059855 : Rat) / 1099511627776)⟩, ⟨((267639637743 : Rat) / 2199023255552), ((133819818875 : Rat) / 1099511627776)⟩, ⟨((-520870590143 : Rat) / 549755813888), ((-260435295071 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G027082P06AtU_exact : edge q11EdgeS005G027082P06U q11EdgeS005G027082Y = q11EdgeS005G027082P06 := by
  refine q11Edge082_exact q11EdgeS005G027082P06U q11EdgeS005G027082Y q11EdgeS005G027082P06LogArgument q11EdgeS005G027082P06AtanArgument q11EdgeS005G027082P06LogValue q11EdgeS005G027082P06AtanValue q11EdgeS005G027082P06
    q11EdgeS005G027082P06LogArgument_exact q11EdgeS005G027082P06AtanArgument_exact q11EdgeS005G027082P06LogValue_exact q11EdgeS005G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P06U = N3.frac (-12567740144532354249639) (13704999256244439445000) := by simp only [q11EdgeS005G027082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-12567740144532354249639 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P06LogValue.lo = N3.frac (267639637743) (1099511627776) := by simp only [q11EdgeS005G027082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P06LogValue.hi = N3.frac (133819818875) (549755813888) := by simp only [q11EdgeS005G027082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (267639637743 : Int) * (2199023255552 : Int) = (267639637743 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) = N3.frac (267639637743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (133819818875 : Int) * (1099511627776 : Int) = (133819818875 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) = N3.frac (133819818875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P06AtanValue.lo = N3.frac (-520870590143) (549755813888) := by simp only [q11EdgeS005G027082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P06AtanValue.hi = N3.frac (-260435295071) (274877906944) := by simp only [q11EdgeS005G027082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((133819818875 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-965691808901 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-965691808901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-12567740144532354249639 : Int) * (-965691808901 : Int) * (15068806040902192946720612024320000 : Int) = (12136563713971164360054020436236739 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (12136563713971164360054020436236739) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-520870590143 : Int) * (23545009438909676479250956288 : Int) = (-14707613213343761052246015625 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.lo) = N3.frac (-14707613213343761052246015625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((12136563713971164360054020436236739 : Int) * 23545009438909676479250956288 + (-14707613213343761052246015625 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (2723691257431157286616570436236739 : Int) * 15068806040902192946720612024320000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.lo)) = N3.frac (2723691257431157286616570436236739) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((267639637743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1931383617809 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1931383617809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-12567740144532354249639 : Int) * (-1931383617809 : Int) * (30137612081804385893441224048640000 : Int) = (24273127428030302901119767352220951 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (24273127428030302901119767352220951) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-260435295071 : Int) * (11772504719454838239625478144 : Int) = (-7353806606657762227363515625 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.hi) = N3.frac (-7353806606657762227363515625) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((24273127428030302901119767352220951 : Int) * 11772504719454838239625478144 + (-7353806606657762227363515625 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (5447382514986431599069167352220951 : Int) * 30137612081804385893441224048640000 * 11772504719454838239625478144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.hi)) = N3.frac (5447382514986431599069167352220951) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt79 : (198737059849 : Int) * 15068806040902192946720612024320000 ≤ (2723691257431157286616570436236739 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2723691257431157286616570436236739 : Int) * 1099511627776 < ((198737059849 : Int)+1) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.lo))) = N3.frac (198737059849) 1099511627776 := root129_rdn_cert (198737059849 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt83 : ((198737059855 : Int)-1) * 30137612081804385893441224048640000 < (5447382514986431599069167352220951 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5447382514986431599069167352220951 : Int) * 1099511627776 ≤ (198737059855 : Int) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.hi))) = N3.frac (198737059855) 1099511627776 := root129_rup_cert (198737059855 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P06.g.lo = N3.frac (198737059849) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (198737059849 : Int) * 1099511627776 = (198737059849 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.lo))) = q11EdgeS005G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P06.g.hi = N3.frac (198737059855) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (198737059855 : Int) * 1099511627776 = (198737059855 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P06AtanValue.hi))) = q11EdgeS005G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P06.l.lo = N3.frac (267639637743) (2199023255552) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (267639637743 : Int) * 2199023255552 = (267639637743 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.lo) = q11EdgeS005G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P06.l.hi = N3.frac (133819818875) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (133819818875 : Int) * 1099511627776 = (133819818875 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P06LogValue.hi) = q11EdgeS005G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P06.a.lo = N3.frac (-520870590143) (549755813888) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-520870590143 : Int) * 549755813888 = (-520870590143 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P06AtanValue.lo = q11EdgeS005G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P06.a.hi = N3.frac (-260435295071) (274877906944) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-260435295071 : Int) * 274877906944 = (-260435295071 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P06AtanValue.hi = q11EdgeS005G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P06_exact : edge (q11EdgeS005G027082X - pinnedEdge 6) q11EdgeS005G027082Y = q11EdgeS005G027082P06 := by
  rw [q11EdgeS005G027082P06U_exact]
  exact q11EdgeS005G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
