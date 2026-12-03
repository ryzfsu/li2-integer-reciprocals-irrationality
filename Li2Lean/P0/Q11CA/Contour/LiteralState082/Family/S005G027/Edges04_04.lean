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

def q11EdgeS005G027082P04U : Rat := ((-9141490330471244388389 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082P04LogArgument : Rat := ((165210922461688592056177311830328122678015321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082P04AtanArgument : Rat := ((-9141490330471244388389 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082P04U_exact : q11EdgeS005G027082X - pinnedEdge 4 = q11EdgeS005G027082P04U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (24 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-9141490330471244388389 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 4) = N3.frac (-9141490330471244388389) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P04U = N3.frac (-9141490330471244388389) (13704999256244439445000) := by simp only [q11EdgeS005G027082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-9141490330471244388389 : Int) * 13704999256244439445000 = (-9141490330471244388389 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 4) = q11EdgeS005G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P04LogArgument_exact : q11EdgeS005G027082P04U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P04LogArgument := by
  have hBridge1 : q11EdgeS005G027082P04U = N3.frac (-9141490330471244388389) (13704999256244439445000) := by simp only [q11EdgeS005G027082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9141490330471244388389 : Int) * (-9141490330471244388389 : Int) * (187827004613660638359783856482271908025000000 : Int) = (83566845462099260939271686830328122678015321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04U * q11EdgeS005G027082P04U) = N3.frac (83566845462099260939271686830328122678015321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04U ^ 2) = (q11EdgeS005G027082P04U * q11EdgeS005G027082P04U) := pow_two q11EdgeS005G027082P04U
  have hBridge8 : (q11EdgeS005G027082P04U ^ 2) = N3.frac (83566845462099260939271686830328122678015321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((83566845462099260939271686830328122678015321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P04U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P04LogArgument = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 = (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P04U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P04AtanArgument_exact : q11EdgeS005G027082P04U / q11EdgeS005G027082Y = q11EdgeS005G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P04U = N3.frac (-9141490330471244388389) (13704999256244439445000) := by simp only [q11EdgeS005G027082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9141490330471244388389 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-9141490330471244388389 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04U / q11EdgeS005G027082Y) = N3.frac (-9141490330471244388389) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P04AtanArgument = N3.frac (-9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-9141490330471244388389 : Int) * 9035711206075000000000 = (-9141490330471244388389 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P04U / q11EdgeS005G027082Y) = q11EdgeS005G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P04LogK : Int := 0
def q11EdgeS005G027082P04LogDown : Rat := ((967120413041 : Rat) / 1099511627776)
def q11EdgeS005G027082P04LogUp : Rat := ((483560206521 : Rat) / 549755813888)
def q11EdgeS005G027082P04LogY : Rat := ((-132391214735 : Rat) / 2066632040817)
theorem q11EdgeS005G027082P04LogK_exact : logRed q11EdgeS005G027082P04LogArgument = q11EdgeS005G027082P04LogK := by
  have hBridge1 : q11EdgeS005G027082P04LogArgument = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (63064923173670870704487536269236025552479081 : Int) * 165210922461688592056177311830328122678015321 + (-55471332005365497139773197229518422895574578 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P04LogArgument.num = (165210922461688592056177311830328122678015321 : Int) ∧ q11EdgeS005G027082P04LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (63064923173670870704487536269236025552479081) (-55471332005365497139773197229518422895574578) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 165210922461688592056177311830328122678015321 := by decide +kernel
  have hInt6 : (165210922461688592056177311830328122678015321 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 165210922461688592056177311830328122678015321 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (165210922461688592056177311830328122678015321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P04LogArgument / pow2z (-1 : Int)) = N3.frac (165210922461688592056177311830328122678015321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (93913502306830319179891928241135954012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 93913502306830319179891928241135954012500000 < (165210922461688592056177311830328122678015321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082P04LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P04LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 165210922461688592056177311830328122678015321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G027082P04LogArgument (-1) he hBridge43
theorem q11EdgeS005G027082P04LogDown_exact : rdn (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK) = q11EdgeS005G027082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogArgument = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165210922461688592056177311830328122678015321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK) = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : (967120413041 : Int) * 187827004613660638359783856482271908025000000 ≤ (165210922461688592056177311830328122678015321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (165210922461688592056177311830328122678015321 : Int) * 1099511627776 < ((967120413041 : Int)+1) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK)) = N3.frac (967120413041) 1099511627776 := root129_rdn_cert (967120413041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P04LogDown = N3.frac (967120413041) (1099511627776) := by simp only [q11EdgeS005G027082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967120413041 : Int) * 1099511627776 = (967120413041 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK)) = q11EdgeS005G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P04LogUp_exact : rup (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK) = q11EdgeS005G027082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogArgument = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165210922461688592056177311830328122678015321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (165210922461688592056177311830328122678015321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK) = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : ((967120413042 : Int)-1) * 187827004613660638359783856482271908025000000 < (165210922461688592056177311830328122678015321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (165210922461688592056177311830328122678015321 : Int) * 1099511627776 ≤ (967120413042 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK)) = N3.frac (967120413042) 1099511627776 := root129_rup_cert (967120413042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P04LogUp = N3.frac (483560206521) (549755813888) := by simp only [q11EdgeS005G027082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967120413042 : Int) * 549755813888 = (483560206521 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P04LogArgument / pow2z q11EdgeS005G027082P04LogK)) = q11EdgeS005G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P04LogY_exact : logCoordinate q11EdgeS005G027082P04LogDown = q11EdgeS005G027082P04LogY := by
  have hBridge1 : q11EdgeS005G027082P04LogDown = N3.frac (967120413041) (1099511627776) := by simp only [q11EdgeS005G027082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((967120413041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-132391214735 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P04LogDown - (1 : Rat)) = N3.frac (-132391214735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((967120413041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2066632040817 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P04LogDown + (1 : Rat)) = N3.frac (2066632040817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-132391214735 : Int) * 1099511627776 * (2066632040817 : Int) = (-132391214735 : Int) * 1099511627776 * (2066632040817 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P04LogDown - (1 : Rat)) / (q11EdgeS005G027082P04LogDown + (1 : Rat))) = N3.frac (-132391214735) (2066632040817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P04LogDown = ((q11EdgeS005G027082P04LogDown - (1 : Rat)) / (q11EdgeS005G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P04LogDown = N3.frac (-132391214735) (2066632040817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-132391214735 : Int) * 2066632040817 = (-132391214735 : Int) * 2066632040817 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P04LogDown = q11EdgeS005G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P04LogH0 : Rat := ((109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348 : Rat) / 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573)
def q11EdgeS005G027082P04LogH1 : Rat := ((8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079 : Rat) / 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357)
def q11EdgeS005G027082P04LogH2 : Rat := ((6016514068236750623661323934097479086840435986121090638297557666153147809888 : Rat) / 29994365522347851014336718788170329441470009434738796560855262005505831500065)
def q11EdgeS005G027082P04LogH3 : Rat := ((201295455225928121801780426659167623266552174407031 : Rat) / 1404569904415466255387106005448369628104676508674317)
def q11EdgeS005G027082P04LogH4 : Rat := ((5237599424121877980487156 : Rat) / 46980647913445821894302379)
def q11EdgeS005G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P04LogP1 : Rat := ((17527433739008881120225 : Rat) / 4270967992131438354027489)
def q11EdgeS005G027082P04LogP2 : Rat := ((307210933475346846613543639416846450904050625 : Rat) / 18241167589811250069962415655173631533826967645121)
def q11EdgeS005G027082P04LogP3 : Rat := ((5384619280388207221296111712282034283733009038609880308540111390625 : Rat) / 77907442915189223413861607242000855692129894635685185872351329884430731169)
def q11EdgeS005G027082P04LogP4 : Rat := ((94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625 : Rat) / 332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641)
def q11EdgeS005G027082P04LogP5 : Rat := ((1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625 : Rat) / 1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449)
def q11EdgeS005G027082P04LogP6 : Rat := ((28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625 : Rat) / 6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561)
theorem q11EdgeS005G027082P04LogH6_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 6 0 = q11EdgeS005G027082P04LogH6 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P04LogH5_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 5 1 = q11EdgeS005G027082P04LogH5 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4270967992131438354027489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH6)) = q11EdgeS005G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 5 0 q11EdgeS005G027082P04LogH6 q11EdgeS005G027082P04LogH5 q11EdgeS005G027082P04LogH6_exact hBridge32
theorem q11EdgeS005G027082P04LogH4_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 4 2 = q11EdgeS005G027082P04LogH4 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH4 = N3.frac (5237599424121877980487156) (46980647913445821894302379) := by simp only [q11EdgeS005G027082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (1 : Int) * (46980647913445821894302379 : Int) = (17527433739008881120225 : Int) * 4270967992131438354027489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH5) = N3.frac (17527433739008881120225) (46980647913445821894302379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46980647913445821894302379 + (17527433739008881120225 : Int) * 9) * (46980647913445821894302379 : Int) = (5237599424121877980487156 : Int) * 9 * 46980647913445821894302379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH5)) = N3.frac (5237599424121877980487156) (46980647913445821894302379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5237599424121877980487156 : Int) * 46980647913445821894302379 = (5237599424121877980487156 : Int) * 46980647913445821894302379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH5)) = q11EdgeS005G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 4 1 q11EdgeS005G027082P04LogH5 q11EdgeS005G027082P04LogH4 q11EdgeS005G027082P04LogH5_exact hBridge32
theorem q11EdgeS005G027082P04LogH3_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 3 3 = q11EdgeS005G027082P04LogH3 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH3 = N3.frac (201295455225928121801780426659167623266552174407031) (1404569904415466255387106005448369628104676508674317) := by simp only [q11EdgeS005G027082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH4 = N3.frac (5237599424121877980487156) (46980647913445821894302379) := by simp only [q11EdgeS005G027082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46980647913445821894302379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200652843487923750769586572206909946872096644096331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (5237599424121877980487156 : Int) * (200652843487923750769586572206909946872096644096331 : Int) = (91801676857767290313407778893953770636504330100 : Int) * 4270967992131438354027489 * 46980647913445821894302379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH4) = N3.frac (91801676857767290313407778893953770636504330100) (200652843487923750769586572206909946872096644096331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200652843487923750769586572206909946872096644096331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1404569904415466255387106005448369628104676508674317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 200652843487923750769586572206909946872096644096331 + (91801676857767290313407778893953770636504330100 : Int) * 7) * (1404569904415466255387106005448369628104676508674317 : Int) = (201295455225928121801780426659167623266552174407031 : Int) * 7 * 200652843487923750769586572206909946872096644096331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH4)) = N3.frac (201295455225928121801780426659167623266552174407031) (1404569904415466255387106005448369628104676508674317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1404569904415466255387106005448369628104676508674317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1404569904415466255387106005448369628104676508674317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (201295455225928121801780426659167623266552174407031 : Int) * 1404569904415466255387106005448369628104676508674317 = (201295455225928121801780426659167623266552174407031 : Int) * 1404569904415466255387106005448369628104676508674317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH4)) = q11EdgeS005G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 3 2 q11EdgeS005G027082P04LogH4 q11EdgeS005G027082P04LogH3 q11EdgeS005G027082P04LogH4_exact hBridge32
theorem q11EdgeS005G027082P04LogH2_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 2 4 = q11EdgeS005G027082P04LogH2 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH2 = N3.frac (6016514068236750623661323934097479086840435986121090638297557666153147809888) (29994365522347851014336718788170329441470009434738796560855262005505831500065) := by simp only [q11EdgeS005G027082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH3 = N3.frac (201295455225928121801780426659167623266552174407031) (1404569904415466255387106005448369628104676508674317) := by simp only [q11EdgeS005G027082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1404569904415466255387106005448369628104676508674317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5998873104469570202867343757634065888294001886947759312171052401101166300013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (201295455225928121801780426659167623266552174407031 : Int) * (5998873104469570202867343757634065888294001886947759312171052401101166300013 : Int) = (3528192753436084158796035292682639709286819834666265225301053010396301975 : Int) * 4270967992131438354027489 * 1404569904415466255387106005448369628104676508674317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH3) = N3.frac (3528192753436084158796035292682639709286819834666265225301053010396301975) (5998873104469570202867343757634065888294001886947759312171052401101166300013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5998873104469570202867343757634065888294001886947759312171052401101166300013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29994365522347851014336718788170329441470009434738796560855262005505831500065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5998873104469570202867343757634065888294001886947759312171052401101166300013 + (3528192753436084158796035292682639709286819834666265225301053010396301975 : Int) * 5) * (29994365522347851014336718788170329441470009434738796560855262005505831500065 : Int) = (6016514068236750623661323934097479086840435986121090638297557666153147809888 : Int) * 5 * 5998873104469570202867343757634065888294001886947759312171052401101166300013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH3)) = N3.frac (6016514068236750623661323934097479086840435986121090638297557666153147809888) (29994365522347851014336718788170329441470009434738796560855262005505831500065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29994365522347851014336718788170329441470009434738796560855262005505831500065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29994365522347851014336718788170329441470009434738796560855262005505831500065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6016514068236750623661323934097479086840435986121090638297557666153147809888 : Int) * 29994365522347851014336718788170329441470009434738796560855262005505831500065 = (6016514068236750623661323934097479086840435986121090638297557666153147809888 : Int) * 29994365522347851014336718788170329441470009434738796560855262005505831500065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH3)) = q11EdgeS005G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 2 3 q11EdgeS005G027082P04LogH3 q11EdgeS005G027082P04LogH2 q11EdgeS005G027082P04LogH3_exact hBridge32
theorem q11EdgeS005G027082P04LogH1_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 1 5 = q11EdgeS005G027082P04LogH1 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH1 = N3.frac (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079) (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357) := by simp only [q11EdgeS005G027082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH2 = N3.frac (6016514068236750623661323934097479086840435986121090638297557666153147809888) (29994365522347851014336718788170329441470009434738796560855262005505831500065) := by simp only [q11EdgeS005G027082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29994365522347851014336718788170329441470009434738796560855262005505831500065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (6016514068236750623661323934097479086840435986121090638297557666153147809888 : Int) * (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) = (21090810334166880901133239053592089481815071660249638584111563119279524772608373106038762154356960 : Int) * 4270967992131438354027489 * 29994365522347851014336718788170329441470009434738796560855262005505831500065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH2) = N3.frac (21090810334166880901133239053592089481815071660249638584111563119279524772608373106038762154356960) (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 + (21090810334166880901133239053592089481815071660249638584111563119279524772608373106038762154356960 : Int) * 3) * (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) = (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079 : Int) * 3 * 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH2)) = N3.frac (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079) (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079 : Int) * 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 = (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079 : Int) * 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH2)) = q11EdgeS005G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 1 4 q11EdgeS005G027082P04LogH2 q11EdgeS005G027082P04LogH1 q11EdgeS005G027082P04LogH2_exact hBridge32
theorem q11EdgeS005G027082P04LogH0_exact : hsum (q11EdgeS005G027082P04LogY ^ 2) 0 6 = q11EdgeS005G027082P04LogH0 := by
  have hBridge1 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge8 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P04LogH0 = N3.frac (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348) (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573) := by simp only [q11EdgeS005G027082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P04LogH1 = N3.frac (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079) (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357) := by simp only [q11EdgeS005G027082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17527433739008881120225 : Int) * (8561422483016729708006008300465990361776797242320248609150485636421969215107724149540655048495376079 : Int) * (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) = (150059765282736617807916817897524779393794238356332715095816540657907064959752671925594579233656742308569070021314188097775 : Int) * 4270967992131438354027489 * 25620995018047688481314625184237194816884946511979996911699122219908069071005347329303848859023057357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH1) = N3.frac (150059765282736617807916817897524779393794238356332715095816540657907064959752671925594579233656742308569070021314188097775) (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 + (150059765282736617807916817897524779393794238356332715095816540657907064959752671925594579233656742308569070021314188097775 : Int) * 1) * (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) = (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348 : Int) * 1 * 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH1)) = N3.frac (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348) (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348 : Int) * 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 = (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348 : Int) * 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P04LogY ^ 2) * q11EdgeS005G027082P04LogH1)) = q11EdgeS005G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 0 5 q11EdgeS005G027082P04LogH1 q11EdgeS005G027082P04LogH0 q11EdgeS005G027082P04LogH1_exact hBridge32
theorem q11EdgeS005G027082P04LogP0_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P04LogP0 := by
  have hBridge1 : q11EdgeS005G027082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P04LogP1_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P04LogP1 := by
  have hBridge1 : q11EdgeS005G027082P04LogP1 = N3.frac (17527433739008881120225) (4270967992131438354027489) := by simp only [q11EdgeS005G027082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17527433739008881120225 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 1 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP0 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17527433739008881120225 : Int) * 4270967992131438354027489 = (17527433739008881120225 : Int) * 4270967992131438354027489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP0 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 0 q11EdgeS005G027082P04LogP0 q11EdgeS005G027082P04LogP1 q11EdgeS005G027082P04LogP0_exact hBridge19
theorem q11EdgeS005G027082P04LogP2_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P04LogP2 := by
  have hBridge1 : q11EdgeS005G027082P04LogP2 = N3.frac (307210933475346846613543639416846450904050625) (18241167589811250069962415655173631533826967645121) := by simp only [q11EdgeS005G027082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP1 = N3.frac (17527433739008881120225) (4270967992131438354027489) := by simp only [q11EdgeS005G027082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18241167589811250069962415655173631533826967645121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17527433739008881120225 : Int) * (17527433739008881120225 : Int) * (18241167589811250069962415655173631533826967645121 : Int) = (307210933475346846613543639416846450904050625 : Int) * 4270967992131438354027489 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP1 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (307210933475346846613543639416846450904050625) (18241167589811250069962415655173631533826967645121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18241167589811250069962415655173631533826967645121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18241167589811250069962415655173631533826967645121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (307210933475346846613543639416846450904050625 : Int) * 18241167589811250069962415655173631533826967645121 = (307210933475346846613543639416846450904050625 : Int) * 18241167589811250069962415655173631533826967645121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP1 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 1 q11EdgeS005G027082P04LogP1 q11EdgeS005G027082P04LogP2 q11EdgeS005G027082P04LogP1_exact hBridge19
theorem q11EdgeS005G027082P04LogP3_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P04LogP3 := by
  have hBridge1 : q11EdgeS005G027082P04LogP3 = N3.frac (5384619280388207221296111712282034283733009038609880308540111390625) (77907442915189223413861607242000855692129894635685185872351329884430731169) := by simp only [q11EdgeS005G027082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP2 = N3.frac (307210933475346846613543639416846450904050625) (18241167589811250069962415655173631533826967645121) := by simp only [q11EdgeS005G027082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (18241167589811250069962415655173631533826967645121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77907442915189223413861607242000855692129894635685185872351329884430731169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (307210933475346846613543639416846450904050625 : Int) * (17527433739008881120225 : Int) * (77907442915189223413861607242000855692129894635685185872351329884430731169 : Int) = (5384619280388207221296111712282034283733009038609880308540111390625 : Int) * 18241167589811250069962415655173631533826967645121 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP2 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (5384619280388207221296111712282034283733009038609880308540111390625) (77907442915189223413861607242000855692129894635685185872351329884430731169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77907442915189223413861607242000855692129894635685185872351329884430731169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77907442915189223413861607242000855692129894635685185872351329884430731169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5384619280388207221296111712282034283733009038609880308540111390625 : Int) * 77907442915189223413861607242000855692129894635685185872351329884430731169 = (5384619280388207221296111712282034283733009038609880308540111390625 : Int) * 77907442915189223413861607242000855692129894635685185872351329884430731169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP2 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 2 q11EdgeS005G027082P04LogP2 q11EdgeS005G027082P04LogP3 q11EdgeS005G027082P04LogP2_exact hBridge19
theorem q11EdgeS005G027082P04LogP4_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P04LogP4 := by
  have hBridge1 : q11EdgeS005G027082P04LogP4 = N3.frac (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625) (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641) := by simp only [q11EdgeS005G027082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP3 = N3.frac (5384619280388207221296111712282034283733009038609880308540111390625) (77907442915189223413861607242000855692129894635685185872351329884430731169) := by simp only [q11EdgeS005G027082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (77907442915189223413861607242000855692129894635685185872351329884430731169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5384619280388207221296111712282034283733009038609880308540111390625 : Int) * (17527433739008881120225 : Int) * (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 : Int) = (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625 : Int) * 77907442915189223413861607242000855692129894635685185872351329884430731169 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP3 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625) (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625 : Int) * 332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 = (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625 : Int) * 332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP3 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 3 q11EdgeS005G027082P04LogP3 q11EdgeS005G027082P04LogP4 q11EdgeS005G027082P04LogP3_exact hBridge19
theorem q11EdgeS005G027082P04LogP5_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P04LogP5 := by
  have hBridge1 : q11EdgeS005G027082P04LogP5 = N3.frac (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625) (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449) := by simp only [q11EdgeS005G027082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP4 = N3.frac (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625) (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641) := by simp only [q11EdgeS005G027082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (94378557646793985719463888388369732336698448846904174393730584236751838120370032562890625 : Int) * (17527433739008881120225 : Int) * (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 : Int) = (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625 : Int) * 332740195039580369887202924470612919699804500155584375476611976881922974948121393887062972195104641 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP4 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625) (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625 : Int) * 1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 = (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625 : Int) * 1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP4 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 4 q11EdgeS005G027082P04LogP4 q11EdgeS005G027082P04LogP5 q11EdgeS005G027082P04LogP4_exact hBridge19
theorem q11EdgeS005G027082P04LogP6_exact : (q11EdgeS005G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P04LogP6 := by
  have hBridge1 : q11EdgeS005G027082P04LogP6 = N3.frac (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625) (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561) := by simp only [q11EdgeS005G027082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P04LogP5 = N3.frac (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625) (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449) := by simp only [q11EdgeS005G027082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge10 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge9.trans hBridge8
  have hInt11 : (1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1654213915537411537798738816803423473679970793272827161072393680819270819046106134845174524272475071514150390625 : Int) * (17527433739008881120225 : Int) * (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 : Int) = (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625 : Int) * 1421122722709619756454552444712909467503764273549309043887790177992077692048366928636541909196728028757884666913472145476449 * 4270967992131438354027489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P04LogP5 * (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625) (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625 : Int) * 6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 = (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625 : Int) * 6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P04LogP5 * (q11EdgeS005G027082P04LogY ^ 2)) = q11EdgeS005G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04LogY ^ 2) 5 q11EdgeS005G027082P04LogP5 q11EdgeS005G027082P04LogP6 q11EdgeS005G027082P04LogP5_exact hBridge19
def q11EdgeS005G027082P04LogPositive : QI := ⟨((-141065555659 : Rat) / 1099511627776), ((-141065555657 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P04LogPositive_exact : logPos q11EdgeS005G027082P04LogArgument q11EdgeS005G027082P04LogK = q11EdgeS005G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P04LogArgument q11EdgeS005G027082P04LogK q11EdgeS005G027082P04LogDown q11EdgeS005G027082P04LogUp q11EdgeS005G027082P04LogY q11EdgeS005G027082P04LogH0 q11EdgeS005G027082P04LogP6 q11EdgeS005G027082P04LogPositive
    q11EdgeS005G027082P04LogDown_exact q11EdgeS005G027082P04LogUp_exact q11EdgeS005G027082P04LogY_exact q11EdgeS005G027082P04LogH0_exact q11EdgeS005G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04LogDown = N3.frac (967120413041) (1099511627776) := by simp only [q11EdgeS005G027082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P04LogUp = N3.frac (483560206521) (549755813888) := by simp only [q11EdgeS005G027082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P04LogY = N3.frac (-132391214735) (2066632040817) := by simp only [q11EdgeS005G027082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P04LogH0 = N3.frac (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348) (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573) := by simp only [q11EdgeS005G027082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P04LogP6 = N3.frac (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625) (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561) := by simp only [q11EdgeS005G027082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (967120413041 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2066632040817 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-132391214735 : Int) * 1 < (0 : Int) * 2066632040817 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082P04LogY) = N3.frac (132391214735) (2066632040817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-132391214735) (2066632040817))
  have hInt18 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-132391214735 : Int) * (109576509413923457864808455060791553777183643301653129094455660246047889352684006176939321587381714956665688422358669389784348 : Int) * (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) = (-14506967187730489509033580773596852075189420063878803794428755413570729054384708410371240129340273691240488375531089974371811031409967780 : Int) * 2066632040817 * 109426449648640721247000538242894028997789849063296796379359843705389982287724253505013727008148058214357119352337355201686573 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0) = N3.frac (-14506967187730489509033580773596852075189420063878803794428755413570729054384708410371240129340273691240488375531089974371811031409967780) (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14506967187730489509033580773596852075189420063878803794428755413570729054384708410371240129340273691240488375531089974371811031409967780 : Int) * (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) = (-29013934375460979018067161547193704150378840127757607588857510827141458108769416820742480258680547382480976751062179948743622062819935560 : Int) * 1 * 226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) = N3.frac (-29013934375460979018067161547193704150378840127757607588857510827141458108769416820742480258680547382480976751062179948743622062819935560) (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12543567136599189528472942581438772795002480940800461013354591868109186457052474149813368794363124884426425305618152392591189028603435455874636967590098417500337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (132391214735 : Int) * (28994124794728414577003244276641757454568304024606083958685405021925213883334770685100978186478324054204728404329086939282871337890625 : Int) * (12543567136599189528472942581438772795002480940800461013354591868109186457052474149813368794363124884426425305618152392591189028603435455874636967590098417500337 : Int) = (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 2066632040817 * 6069569661583467521852244977333017951527261366954655593432412984497668510315885249163799156910535933252306224842530848836951799655465438131948106561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) = N3.frac (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375) (12543567136599189528472942581438772795002480940800461013354591868109186457052474149813368794363124884426425305618152392591189028603435455874636967590098417500337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2066632040817 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-132391214735 : Int) * (-132391214735 : Int) * (4270967992131438354027489 : Int) = (17527433739008881120225 : Int) * 2066632040817 * 2066632040817 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) = N3.frac (17527433739008881120225) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082P04LogY ^ 2) = (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogY) := pow_two q11EdgeS005G027082P04LogY
  have hBridge39 : (q11EdgeS005G027082P04LogY ^ 2) = N3.frac (17527433739008881120225) (4270967992131438354027489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4270967992131438354027489 - (17527433739008881120225 : Int) * 1) * (4270967992131438354027489 : Int) = (4253440558392429472907264 : Int) * 1 * 4270967992131438354027489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2)) = N3.frac (4253440558392429472907264) (4270967992131438354027489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12543567136599189528472942581438772795002480940800461013354591868109186457052474149813368794363124884426425305618152392591189028603435455874636967590098417500337 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4270967992131438354027489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12492090154743413165299538473654368743265838299701717160924846543506547986977114212266117161733944304005322347188254066601978337788744210029626819182888235302912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4253440558392429472907264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 4270967992131438354027489 * (12492090154743413165299538473654368743265838299701717160924846543506547986977114212266117161733944304005322347188254066601978337788744210029626819182888235302912 : Int) = (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 12543567136599189528472942581438772795002480940800461013354591868109186457052474149813368794363124884426425305618152392591189028603435455874636967590098417500337 * (4253440558392429472907264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))) = N3.frac (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375) (12492090154743413165299538473654368743265838299701717160924846543506547986977114212266117161733944304005322347188254066601978337788744210029626819182888235302912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12492090154743413165299538473654368743265838299701717160924846543506547986977114212266117161733944304005322347188254066601978337788744210029626819182888235302912 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * (6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 : Int) = (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 1 * 12492090154743413165299538473654368743265838299701717160924846543506547986977114212266117161733944304005322347188254066601978337788744210029626819182888235302912 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2)))) = N3.frac (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375) (6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G027082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G027082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G027082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((483560206521 : Int) * 1099511627776 - (967120413041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (967120413041 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (967120413041 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (967120413041 : Int) = (1 : Int) * 1099511627776 * (967120413041 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) / q11EdgeS005G027082P04LogDown) = N3.frac (1) (967120413041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29013934375460979018067161547193704150378840127757607588857510827141458108769416820742480258680547382480976751062179948743622062819935560 : Int) * 6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 - (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141) * (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Int) = (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795 : Int) * 226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 * 6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) = N3.frac (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795) (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795 : Int) * 1 + (0 : Int) * 480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112) * (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Int) = (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795 : Int) * 480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogK : Rat) * L2.lo)) = N3.frac (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795) (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29013934375460979018067161547193704150378840127757607588857510827141458108769416820742480258680547382480976751062179948743622062819935560 : Int) * 6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 + (3838567401752277330270140705820538655835539344846388785161758324568148374339376863663186668244602673283133977829886052585082526202054476318359375 : Int) * 226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141) * (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) = (-20568174205186909989397018291990712508026201159476606112005609598493852393490409309752333600675939004979491957166800011355120838483327326273053172282956218094015 : Int) * 226144206956729066340699535488809542395966012952167454111654530332888250398147056507614383988448333135232574416774193659525752999376850141 * 6246045077371706582649769236827184371632919149850858580462423271753273993488557106133058580866972152002661173594127033300989168894372105014813409591444117651456 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) = N3.frac (-20568174205186909989397018291990712508026201159476606112005609598493852393490409309752333600675939004979491957166800011355120838483327326273053172282956218094015) (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (967120413041 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20568174205186909989397018291990712508026201159476606112005609598493852393490409309752333600675939004979491957166800011355120838483327326273053172282956218094015 : Int) * 967120413041 + (1 : Int) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704) * (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) = (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071 : Int) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 * 967120413041 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) / q11EdgeS005G027082P04LogDown)) = N3.frac (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071) (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071 : Int) * 1 + (0 : Int) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704) * (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Int) = (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071 : Int) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) / q11EdgeS005G027082P04LogDown)) + ((q11EdgeS005G027082P04LogK : Rat) * L2.hi)) = N3.frac (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071) (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 : Nat) := by decide +kernel
  have hInt114 : (-141065555659 : Int) * 480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 ≤ (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-61704522615561321107570924726680999125747299841382817009075935139354472091253211424106649066064821145685385540312085636697948317902080081528194633238221681625795 : Int) * 1099511627776 < ((-141065555659 : Int)+1) * 480945470957621406864032231235693196615734774538516110695606591925002097498618897172245510726756855704204910366747781564176166004866652086140632538541197059162112 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogK : Rat) * L2.lo))) = N3.frac (-141065555659) 1099511627776 := root129_rdn_cert (-141065555659 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 : Nat) := by decide +kernel
  have hInt118 : ((-141065555657 : Int)-1) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 < (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-20568174205021144532661614426038129015983649119615119262647602707362095689024490158190486033879332241594391731869471021066236540143583980267361869074834534683071 : Int) * 1099511627776 ≤ (-141065555657 : Int) * 160315156985873802288010743745231065538578258179505370231868863975000699166206299057415170242252285234734970122249260521392055334955550695380210846180399019720704 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) / q11EdgeS005G027082P04LogDown)) + ((q11EdgeS005G027082P04LogK : Rat) * L2.hi))) = N3.frac (-141065555657) 1099511627776 := root129_rup_cert (-141065555657 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082P04LogPositive.lo = N3.frac (-141065555659) (1099511627776) := by simp only [q11EdgeS005G027082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082P04LogPositive.hi = N3.frac (-141065555657) (1099511627776) := by simp only [q11EdgeS005G027082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-141065555659 : Int) * 1099511627776 = (-141065555659 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogK : Rat) * L2.lo))) = q11EdgeS005G027082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-141065555657 : Int) * 1099511627776 = (-141065555657 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082P04LogY * q11EdgeS005G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P04LogY) * q11EdgeS005G027082P04LogP6) / ((1 : Rat) - (q11EdgeS005G027082P04LogY ^ 2))))) + ((q11EdgeS005G027082P04LogUp - q11EdgeS005G027082P04LogDown) / q11EdgeS005G027082P04LogDown)) + ((q11EdgeS005G027082P04LogK : Rat) * L2.hi))) = q11EdgeS005G027082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082P04LogValue : QI := ⟨((-141065555659 : Rat) / 1099511627776), ((-141065555657 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P04LogValue_exact : logI q11EdgeS005G027082P04LogArgument = q11EdgeS005G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P04LogArgument q11EdgeS005G027082P04LogK q11EdgeS005G027082P04LogPositive q11EdgeS005G027082P04LogValue q11EdgeS005G027082P04LogK_exact q11EdgeS005G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04LogArgument = N3.frac (165210922461688592056177311830328122678015321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (165210922461688592056177311830328122678015321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P04LogPositive.lo = N3.frac (-141065555659) (1099511627776) := by simp only [q11EdgeS005G027082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P04LogPositive.hi = N3.frac (-141065555657) (1099511627776) := by simp only [q11EdgeS005G027082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P04LogValue.lo = N3.frac (-141065555659) (1099511627776) := by simp only [q11EdgeS005G027082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P04LogValue.hi = N3.frac (-141065555657) (1099511627776) := by simp only [q11EdgeS005G027082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-141065555659 : Int) * 1099511627776 = (-141065555659 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P04LogPositive.lo = q11EdgeS005G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-141065555657 : Int) * 1099511627776 = (-141065555657 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P04LogPositive.hi = q11EdgeS005G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P04AtanMagnitude : Rat := ((9141490330471244388389 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P04AtanReduced : Rat := ((9035711206075000000000 : Rat) / 9141490330471244388389)
def q11EdgeS005G027082P04AtanRatio : Rat := ((8718373832886266834833 : Rat) / 63673094940109977553556)
def q11EdgeS005G027082P04AtanDown : Rat := ((75274756265 : Rat) / 549755813888)
def q11EdgeS005G027082P04AtanUp : Rat := ((150549512531 : Rat) / 1099511627776)
def q11EdgeS005G027082P04AtanIndex : Nat := 3
theorem q11EdgeS005G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P04AtanArgument = q11EdgeS005G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P04AtanArgument = N3.frac (-9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-9141490330471244388389 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P04AtanArgument) = N3.frac (9141490330471244388389) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-9141490330471244388389) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082P04AtanMagnitude = N3.frac (9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9141490330471244388389 : Int) * 9035711206075000000000 = (9141490330471244388389 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P04AtanArgument) = q11EdgeS005G027082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P04AtanMagnitude = q11EdgeS005G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P04AtanMagnitude = N3.frac (9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (9141490330471244388389 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (9141490330471244388389 : Int) = (9035711206075000000000 : Int) * 1 * (9141490330471244388389 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082P04AtanMagnitude) = N3.frac (9035711206075000000000) (9141490330471244388389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082P04AtanReduced = N3.frac (9035711206075000000000) (9141490330471244388389) := by simp only [q11EdgeS005G027082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 9141490330471244388389 = (9035711206075000000000 : Int) * 9141490330471244388389 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082P04AtanMagnitude) = q11EdgeS005G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082P04AtanIndex_exact : atIdx q11EdgeS005G027082P04AtanReduced = q11EdgeS005G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P04AtanReduced = N3.frac (9035711206075000000000) (9141490330471244388389) := by simp only [q11EdgeS005G027082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9141490330471244388389 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9141490330471244388389 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9141490330471244388389 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9141490330471244388389 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9141490330471244388389 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9141490330471244388389 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P04AtanIndex]
theorem q11EdgeS005G027082P04AtanRatio_exact : (q11EdgeS005G027082P04AtanReduced - (q11EdgeS005G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P04AtanReduced * ((q11EdgeS005G027082P04AtanIndex : Rat) / 4)) = q11EdgeS005G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P04AtanReduced = N3.frac (9035711206075000000000) (9141490330471244388389) := by simp only [q11EdgeS005G027082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36565961321884977553556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (3 : Int) * 9141490330471244388389) * (36565961321884977553556 : Int) = (8718373832886266834833 : Int) * 9141490330471244388389 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P04AtanReduced - ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (8718373832886266834833) (36565961321884977553556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (3 : Int) * (9141490330471244388389 : Int) = (6776783404556250000000 : Int) * 9141490330471244388389 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P04AtanReduced * ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (6776783404556250000000) (9141490330471244388389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9141490330471244388389 + (6776783404556250000000 : Int) * 1) * (9141490330471244388389 : Int) = (15918273735027494388389 : Int) * 1 * 9141490330471244388389 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P04AtanReduced * ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15918273735027494388389) (9141490330471244388389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36565961321884977553556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9141490330471244388389 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63673094940109977553556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15918273735027494388389 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8718373832886266834833 : Int) * 9141490330471244388389 * (63673094940109977553556 : Int) = (8718373832886266834833 : Int) * 36565961321884977553556 * (15918273735027494388389 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P04AtanReduced - ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P04AtanReduced * ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8718373832886266834833) (63673094940109977553556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P04AtanRatio = N3.frac (8718373832886266834833) (63673094940109977553556) := by simp only [q11EdgeS005G027082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (63673094940109977553556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (63673094940109977553556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (8718373832886266834833 : Int) * 63673094940109977553556 = (8718373832886266834833 : Int) * 63673094940109977553556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P04AtanReduced - ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P04AtanReduced * ((q11EdgeS005G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P04AtanDown_exact : rdn q11EdgeS005G027082P04AtanRatio = q11EdgeS005G027082P04AtanDown := by
  have hBridge1 : q11EdgeS005G027082P04AtanRatio = N3.frac (8718373832886266834833) (63673094940109977553556) := by simp only [q11EdgeS005G027082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (63673094940109977553556 : Nat) := by decide +kernel
  have hInt3 : (150549512530 : Int) * 63673094940109977553556 ≤ (8718373832886266834833 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8718373832886266834833 : Int) * 1099511627776 < ((150549512530 : Int)+1) * 63673094940109977553556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P04AtanRatio) = N3.frac (150549512530) 1099511627776 := root129_rdn_cert (150549512530 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (150549512530 : Int) * 549755813888 = (75274756265 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P04AtanRatio) = q11EdgeS005G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P04AtanUp_exact : rup q11EdgeS005G027082P04AtanRatio = q11EdgeS005G027082P04AtanUp := by
  have hBridge1 : q11EdgeS005G027082P04AtanRatio = N3.frac (8718373832886266834833) (63673094940109977553556) := by simp only [q11EdgeS005G027082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (63673094940109977553556 : Nat) := by decide +kernel
  have hInt3 : ((150549512531 : Int)-1) * 63673094940109977553556 < (8718373832886266834833 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8718373832886266834833 : Int) * 1099511627776 ≤ (150549512531 : Int) * 63673094940109977553556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P04AtanRatio) = N3.frac (150549512531) 1099511627776 := root129_rup_cert (150549512531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P04AtanUp = N3.frac (150549512531) (1099511627776) := by simp only [q11EdgeS005G027082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (150549512531 : Int) * 1099511627776 = (150549512531 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P04AtanRatio) = q11EdgeS005G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P04AtanH0 : Rat := ((1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G027082P04AtanH1 : Rat := ((1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G027082P04AtanH2 : Rat := ((18879117062241428420339545308756618643744557393646763325991496735609379637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G027082P04AtanH3 : Rat := ((8913199243737120392643150439409591597732558174239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G027082P04AtanH4 : Rat := ((3273549403563433819689959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P04AtanP1 : Rat := ((5666288930755156750225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082P04AtanP2 : Rat := ((32106830246798417568999646735910383037550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082P04AtanP3 : Rat := ((181926576829068731001938237195677954810995994413552944118917640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082P04AtanP4 : Rat := ((1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082P04AtanP5 : Rat := ((5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082P04AtanP6 : Rat := ((33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082P04AtanH6_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 6 0 = q11EdgeS005G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P04AtanH5_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 5 1 = q11EdgeS005G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5666288930755156750225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH6)) = q11EdgeS005G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 5 0 q11EdgeS005G027082P04AtanH6 q11EdgeS005G027082P04AtanH5 q11EdgeS005G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2905a32a074dd6c2 : q11EdgeS005G027082P04AtanH4 = N3.frac (3273549403563433819689959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanH4_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 4 2 = q11EdgeS005G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH4 = N3.frac (3273549403563433819689959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2905a32a074dd6c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5666288930755156750225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5666288930755156750225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH5) = N3.frac (-5666288930755156750225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5666288930755156750225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3273549403563433819689959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH5)) = N3.frac (3273549403563433819689959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3273549403563433819689959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3273549403563433819689959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH5)) = q11EdgeS005G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 4 1 q11EdgeS005G027082P04AtanH5 q11EdgeS005G027082P04AtanH4 q11EdgeS005G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_921b775e3435037b : q11EdgeS005G027082P04AtanH3 = N3.frac (8913199243737120392643150439409591597732558174239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanH3_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 3 3 = q11EdgeS005G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH3 = N3.frac (8913199243737120392643150439409591597732558174239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_921b775e3435037b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH4 = N3.frac (3273549403563433819689959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2905a32a074dd6c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5666288930755156750225 : Int) * (3273549403563433819689959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-18548876749691630534592780431772798055503490775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH4) = N3.frac (-18548876749691630534592780431772798055503490775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-18548876749691630534592780431772798055503490775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8913199243737120392643150439409591597732558174239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH4)) = N3.frac (8913199243737120392643150439409591597732558174239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8913199243737120392643150439409591597732558174239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8913199243737120392643150439409591597732558174239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH4)) = q11EdgeS005G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 3 2 q11EdgeS005G027082P04AtanH4 q11EdgeS005G027082P04AtanH3 q11EdgeS005G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c2db8c73947a6df : q11EdgeS005G027082P04AtanH2 = N3.frac (18879117062241428420339545308756618643744557393646763325991496735609379637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanH2_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 2 4 = q11EdgeS005G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH2 = N3.frac (18879117062241428420339545308756618643744557393646763325991496735609379637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c2db8c73947a6df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH3 = N3.frac (8913199243737120392643150439409591597732558174239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_921b775e3435037b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5666288930755156750225 : Int) * (8913199243737120392643150439409591597732558174239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-50504762212402879685919588295059182089983335441909640983804082552453775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH3) = N3.frac (-50504762212402879685919588295059182089983335441909640983804082552453775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-50504762212402879685919588295059182089983335441909640983804082552453775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18879117062241428420339545308756618643744557393646763325991496735609379637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH3)) = N3.frac (18879117062241428420339545308756618643744557393646763325991496735609379637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18879117062241428420339545308756618643744557393646763325991496735609379637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18879117062241428420339545308756618643744557393646763325991496735609379637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH3)) = q11EdgeS005G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 2 3 q11EdgeS005G027082P04AtanH3 q11EdgeS005G027082P04AtanH2 q11EdgeS005G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7644ea0d9a71a0b7 : q11EdgeS005G027082P04AtanH1 = N3.frac (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanH1_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 1 5 = q11EdgeS005G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH1 = N3.frac (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7644ea0d9a71a0b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH2 = N3.frac (18879117062241428420339545308756618643744557393646763325991496735609379637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c2db8c73947a6df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5666288930755156750225 : Int) * (18879117062241428420339545308756618643744557393646763325991496735609379637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-21394906406441883906679387712901325322339238335568018870162577016392003118429398714341042033665 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH2) = N3.frac (-21394906406441883906679387712901325322339238335568018870162577016392003118429398714341042033665) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-21394906406441883906679387712901325322339238335568018870162577016392003118429398714341042033665 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH2)) = N3.frac (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH2)) = q11EdgeS005G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 1 4 q11EdgeS005G027082P04AtanH2 q11EdgeS005G027082P04AtanH1 q11EdgeS005G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a22ac889a58243c3 : q11EdgeS005G027082P04AtanH0 = N3.frac (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanH0_exact : hsum (-q11EdgeS005G027082P04AtanDown ^ 2) 0 6 = q11EdgeS005G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge8 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (-5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P04AtanH0 = N3.frac (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a22ac889a58243c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P04AtanH1 = N3.frac (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7644ea0d9a71a0b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5666288930755156750225 : Int) * (1905999645537816823254453479963530465588694920509692879011738248791939077566445472595441153600511 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-10799944693534183860228816001307495779070669779143042765715106154314678634035214566807427741702842759346416944659364975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH1) = N3.frac (-10799944693534183860228816001307495779070669779143042765715106154314678634035214566807427741702842759346416944659364975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-10799944693534183860228816001307495779070669779143042765715106154314678634035214566807427741702842759346416944659364975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH1)) = N3.frac (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P04AtanDown ^ 2)) * q11EdgeS005G027082P04AtanH1)) = q11EdgeS005G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P04AtanDown ^ 2) 0 5 q11EdgeS005G027082P04AtanH1 q11EdgeS005G027082P04AtanH0 q11EdgeS005G027082P04AtanH1_exact hBridge33
theorem q11EdgeS005G027082P04AtanP0_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1838e92ac2e3d64 : q11EdgeS005G027082P04AtanP1 = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP1_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP1 = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1838e92ac2e3d64
  have hBridge2 : q11EdgeS005G027082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP0 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5666288930755156750225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5666288930755156750225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP0 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 0 q11EdgeS005G027082P04AtanP0 q11EdgeS005G027082P04AtanP1 q11EdgeS005G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7e9097d524176a6 : q11EdgeS005G027082P04AtanP2 = N3.frac (32106830246798417568999646735910383037550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP2_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP2 = N3.frac (32106830246798417568999646735910383037550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e7e9097d524176a6
  have hBridge2 : q11EdgeS005G027082P04AtanP1 = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1838e92ac2e3d64
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5666288930755156750225 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32106830246798417568999646735910383037550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP1 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (32106830246798417568999646735910383037550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32106830246798417568999646735910383037550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32106830246798417568999646735910383037550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP1 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 1 q11EdgeS005G027082P04AtanP1 q11EdgeS005G027082P04AtanP2 q11EdgeS005G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8397c19ba326df30 : q11EdgeS005G027082P04AtanP3 = N3.frac (181926576829068731001938237195677954810995994413552944118917640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP3_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP3 = N3.frac (181926576829068731001938237195677954810995994413552944118917640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8397c19ba326df30
  have hBridge2 : q11EdgeS005G027082P04AtanP2 = N3.frac (32106830246798417568999646735910383037550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e7e9097d524176a6
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32106830246798417568999646735910383037550625 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (181926576829068731001938237195677954810995994413552944118917640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP2 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (181926576829068731001938237195677954810995994413552944118917640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181926576829068731001938237195677954810995994413552944118917640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (181926576829068731001938237195677954810995994413552944118917640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP2 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 2 q11EdgeS005G027082P04AtanP2 q11EdgeS005G027082P04AtanP3 q11EdgeS005G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_834e05162203fdbe : q11EdgeS005G027082P04AtanP4 = N3.frac (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP4_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP4 = N3.frac (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834e05162203fdbe
  have hBridge2 : q11EdgeS005G027082P04AtanP3 = N3.frac (181926576829068731001938237195677954810995994413552944118917640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8397c19ba326df30
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181926576829068731001938237195677954810995994413552944118917640625 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP3 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP3 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 3 q11EdgeS005G027082P04AtanP3 q11EdgeS005G027082P04AtanP4 q11EdgeS005G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_189b794f3a801118 : q11EdgeS005G027082P04AtanP5 = N3.frac (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP5_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP5 = N3.frac (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_189b794f3a801118
  have hBridge2 : q11EdgeS005G027082P04AtanP4 = N3.frac (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834e05162203fdbe
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1030848548496729735223228770182172626567440227190603028466762526631978652688799437890625 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP4 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP4 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 4 q11EdgeS005G027082P04AtanP4 q11EdgeS005G027082P04AtanP5 q11EdgeS005G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b6f5031a80cfceb : q11EdgeS005G027082P04AtanP6 = N3.frac (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanP6_exact : (q11EdgeS005G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P04AtanP6 = N3.frac (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b6f5031a80cfceb
  have hBridge2 : q11EdgeS005G027082P04AtanP5 = N3.frac (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_189b794f3a801118
  have hBridge3 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75274756265 : Int) * (75274756265 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5666288930755156750225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P04AtanDown ^ 2) = (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanDown) := pow_two q11EdgeS005G027082P04AtanDown
  have hBridge10 : (q11EdgeS005G027082P04AtanDown ^ 2) = N3.frac (5666288930755156750225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5841085719632040079754160995232056990290603319675419598987882842228614377765074003835918730055541103994140625 : Int) * (5666288930755156750225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P04AtanP5 * (q11EdgeS005G027082P04AtanDown ^ 2)) = N3.frac (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P04AtanP5 * (q11EdgeS005G027082P04AtanDown ^ 2)) = q11EdgeS005G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P04AtanDown ^ 2) 5 q11EdgeS005G027082P04AtanP5 q11EdgeS005G027082P04AtanP6 q11EdgeS005G027082P04AtanP5_exact hBridge19
def q11EdgeS005G027082P04AtanSeries : QI := ⟨((513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435 : Rat) / (9009 * 2 ^ 507)), ((513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G027082P04AtanShifted : QI := ⟨((1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G027082P04AtanPositive : QI := ⟨((1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G027082P04AtanValue : QI := ⟨((-869952761273 : Rat) / 1099511627776), ((-434976380635 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c69a34ab3646c8ee : q11EdgeS005G027082P04AtanSeries.lo = N3.frac (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d982ae969c09333e : q11EdgeS005G027082P04AtanSeries.hi = N3.frac (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanSeries_exact : atser q11EdgeS005G027082P04AtanRatio = q11EdgeS005G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P04AtanRatio q11EdgeS005G027082P04AtanDown q11EdgeS005G027082P04AtanUp q11EdgeS005G027082P04AtanH0 q11EdgeS005G027082P04AtanP6 q11EdgeS005G027082P04AtanSeries
    q11EdgeS005G027082P04AtanDown_exact q11EdgeS005G027082P04AtanUp_exact q11EdgeS005G027082P04AtanH0_exact q11EdgeS005G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04AtanDown = N3.frac (75274756265) (549755813888) := by simp only [q11EdgeS005G027082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P04AtanUp = N3.frac (150549512531) (1099511627776) := by simp only [q11EdgeS005G027082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P04AtanH0 = N3.frac (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a22ac889a58243c3
  have hBridge7 : q11EdgeS005G027082P04AtanP6 = N3.frac (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b6f5031a80cfceb
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (75274756265 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (75274756265 : Int) * (1736757834128953758162771170520262063703825926344540447851127602910791573375409070470638109194952935741709147681428538257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (130734022655386292725158354057881480089231399753573124625427573314523540224049781124347492508670537606103363086240423084310902930105 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) = N3.frac (130734022655386292725158354057881480089231399753573124625427573314523540224049781124347492508670537606103363086240423084310902930105) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75274756265 : Int) * (33097279356743047687050306438135289339293654949827927648090766419241896484259473798584027619736732415037929262146905251816650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) = N3.frac (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat)) = N3.frac (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((130734022655386292725158354057881480089231399753573124625427573314523540224049781124347492508670537606103363086240423084310902930105 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) - ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat))) = N3.frac (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((130734022655386292725158354057881480089231399753573124625427573314523540224049781124347492508670537606103363086240423084310902930105 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2491389636613448898875983813924194206110582763609308057400087134805480563928992299205566381197710636009504945938419583454546806623013916015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (513655140344812745738884913636947333561068992854591018642690026481608542455373339913367543841622837646952007747768255203631778235061477127334092874028270685 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) + ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat))) = N3.frac (513655140344812745738884913636947333561068992854591018642690026481608542455373339913367543841622837646952007747768255203631778235061477127334092874028270685) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((150549512531 : Int) * 549755813888 - (75274756265 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P04AtanUp - q11EdgeS005G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((513655140344812745738884913636947333561068992854591018642690026481608542455373339913367543841622837646952007747768255203631778235061477127334092874028270685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) + ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P04AtanUp - q11EdgeS005G027082P04AtanDown)) = N3.frac (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082P04AtanSeries.lo = N3.frac (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c69a34ab3646c8ee
  have hBridge52 : q11EdgeS005G027082P04AtanSeries.hi = N3.frac (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d982ae969c09333e
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) - ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat))) = q11EdgeS005G027082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanH0) + ((q11EdgeS005G027082P04AtanDown * q11EdgeS005G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P04AtanUp - q11EdgeS005G027082P04AtanDown)) = q11EdgeS005G027082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d214ff26e3845640 : q11EdgeS005G027082P04AtanShifted.lo = N3.frac (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccdb759db55ac956 : q11EdgeS005G027082P04AtanShifted.hi = N3.frac (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanShifted_exact : atanS q11EdgeS005G027082P04AtanReduced = q11EdgeS005G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P04AtanReduced q11EdgeS005G027082P04AtanRatio q11EdgeS005G027082P04AtanIndex q11EdgeS005G027082P04AtanSeries q11EdgeS005G027082P04AtanShifted
    q11EdgeS005G027082P04AtanIndex_exact q11EdgeS005G027082P04AtanRatio_exact q11EdgeS005G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P04AtanSeries.lo = N3.frac (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c69a34ab3646c8ee
  have hBridge9 : q11EdgeS005G027082P04AtanSeries.hi = N3.frac (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d982ae969c09333e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (513655140341359679702538673463105219994970059684921750932327525514052021686532943851761960514923922642611980806259081348561128692393475253354595586430614435 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P04AtanSeries.lo) = N3.frac (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (513655140348245830784026121402147139401304177821447600755393728275808999614707443184244895949980239707803936357165091241531284126866297783205028928999507037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P04AtanSeries.hi) = N3.frac (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P04AtanShifted.lo = N3.frac (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d214ff26e3845640
  have hBridge21 : q11EdgeS005G027082P04AtanShifted.hi = N3.frac (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccdb759db55ac956
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P04AtanSeries.lo) = q11EdgeS005G027082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P04AtanSeries.hi) = q11EdgeS005G027082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e4ae914479546773 : q11EdgeS005G027082P04AtanPositive.lo = N3.frac (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0d9f41c093ba948 : q11EdgeS005G027082P04AtanPositive.hi = N3.frac (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P04AtanPositive_exact : atanP q11EdgeS005G027082P04AtanMagnitude = q11EdgeS005G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P04AtanMagnitude q11EdgeS005G027082P04AtanReduced q11EdgeS005G027082P04AtanShifted q11EdgeS005G027082P04AtanPositive
    q11EdgeS005G027082P04AtanReduced_exact q11EdgeS005G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04AtanMagnitude = N3.frac (9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (9141490330471244388389 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082P04AtanShifted.lo = N3.frac (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d214ff26e3845640
  have hBridge24 : q11EdgeS005G027082P04AtanShifted.hi = N3.frac (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccdb759db55ac956
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1403183778661751544092010816787427059359040761573704516037741298007307848548866287143525271511396312514676119544485256896018660458363936970018081052554397790703042511479553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P04AtanShifted.hi) = N3.frac (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1403183778658467971377557040968927221867040387799270431412190490068524379264667175328937807982454223272930786719581858895493655730023842079015972364014276028060071521180927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P04AtanShifted.lo) = N3.frac (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082P04AtanPositive.lo = N3.frac (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4ae914479546773
  have hBridge46 : q11EdgeS005G027082P04AtanPositive.hi = N3.frac (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0d9f41c093ba948
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P04AtanShifted.hi) = q11EdgeS005G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P04AtanShifted.lo) = q11EdgeS005G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082P04AtanValue_exact : atanI q11EdgeS005G027082P04AtanArgument = q11EdgeS005G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P04AtanArgument q11EdgeS005G027082P04AtanMagnitude q11EdgeS005G027082P04AtanPositive q11EdgeS005G027082P04AtanValue
    q11EdgeS005G027082P04AtanMagnitude_exact q11EdgeS005G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04AtanArgument = N3.frac (-9141490330471244388389) (9035711206075000000000) := by simp only [q11EdgeS005G027082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-9141490330471244388389 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P04AtanPositive.lo = N3.frac (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4ae914479546773
  have hBridge10 : q11EdgeS005G027082P04AtanPositive.hi = N3.frac (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0d9f41c093ba948
  have hBridge11 : (-q11EdgeS005G027082P04AtanPositive.hi) = N3.frac (-1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-869952761273 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 478023019236413927961889560229592580859968578248136195177265374876948471913234082659843144608582524142703965469643470763166538867522861858938280851504453713670303217876992 rfl
  have hInt14 : (-1424132258751260657778533482448033143391358645266980320515736957093905073970908884540025951921038407848777621074883872402072269660966766698621828861470300132648975292146433 : Int) * 1099511627776 < ((-869952761273 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1321902272910579608839186244135632075043335144457062211100503908276009863768511099526642467071353422620744407168612674239399273157738460529821283665871546286329696782123007 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P04AtanPositive.hi)) = N3.frac (-869952761273) 1099511627776 := root129_rdn_cert (-869952761273 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P04AtanPositive.lo) = N3.frac (-1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-869952761270 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 488498825027550686486547074283458704009686011794498479024048631758850196908648211193739090449921464611273799430436827297485494958059155448952587202764502521604168795291647 rfl
  have hInt19 : (-1424132258747977085055080080168798338215352892470720112610669630541595612655320926309673696713687592696099860191580794667730023069435391082606891112803871758062206479260927 : Int) * 1099511627776 ≤ (-869952761270 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1311426467119442850314528730081765951893617710910699927253720651394108138773096970992746521230014482152174573207819317705080317067202166939806977314611497478395831204708352 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P04AtanPositive.lo)) = N3.frac (-869952761270) 1099511627776 := root129_rup_cert (-869952761270 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P04AtanValue.lo = N3.frac (-869952761273) (1099511627776) := by simp only [q11EdgeS005G027082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P04AtanValue.hi = N3.frac (-434976380635) (549755813888) := by simp only [q11EdgeS005G027082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-869952761273 : Int) * 1099511627776 = (-869952761273 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P04AtanPositive.hi)) = q11EdgeS005G027082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-869952761270 : Int) * 549755813888 = (-434976380635 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P04AtanPositive.lo)) = q11EdgeS005G027082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P04 : EV := ⟨⟨((206881273997 : Rat) / 1099511627776), ((206881274001 : Rat) / 1099511627776)⟩, ⟨((-141065555659 : Rat) / 2199023255552), ((-141065555657 : Rat) / 2199023255552)⟩, ⟨((-869952761273 : Rat) / 1099511627776), ((-434976380635 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G027082P04AtU_exact : edge q11EdgeS005G027082P04U q11EdgeS005G027082Y = q11EdgeS005G027082P04 := by
  refine q11Edge082_exact q11EdgeS005G027082P04U q11EdgeS005G027082Y q11EdgeS005G027082P04LogArgument q11EdgeS005G027082P04AtanArgument q11EdgeS005G027082P04LogValue q11EdgeS005G027082P04AtanValue q11EdgeS005G027082P04
    q11EdgeS005G027082P04LogArgument_exact q11EdgeS005G027082P04AtanArgument_exact q11EdgeS005G027082P04LogValue_exact q11EdgeS005G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P04U = N3.frac (-9141490330471244388389) (13704999256244439445000) := by simp only [q11EdgeS005G027082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-9141490330471244388389 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P04LogValue.lo = N3.frac (-141065555659) (1099511627776) := by simp only [q11EdgeS005G027082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P04LogValue.hi = N3.frac (-141065555657) (1099511627776) := by simp only [q11EdgeS005G027082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-141065555659 : Int) * (2199023255552 : Int) = (-141065555659 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) = N3.frac (-141065555659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-141065555657 : Int) * (2199023255552 : Int) = (-141065555657 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) = N3.frac (-141065555657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P04AtanValue.lo = N3.frac (-869952761273) (1099511627776) := by simp only [q11EdgeS005G027082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P04AtanValue.hi = N3.frac (-434976380635) (549755813888) := by simp only [q11EdgeS005G027082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-141065555657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2340088811209 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2340088811209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-9141490330471244388389 : Int) * (-2340088811209 : Int) * (30137612081804385893441224048640000 : Int) = (21391899240111022829584127292652301 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (21391899240111022829584127292652301) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-869952761273 : Int) * (47090018877819352958501912576 : Int) = (-24564505980594798069792109375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.lo) = N3.frac (-24564505980594798069792109375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21391899240111022829584127292652301 : Int) * 47090018877819352958501912576 + (-24564505980594798069792109375 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (5670615412530352064917177292652301 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.lo)) = N3.frac (5670615412530352064917177292652301) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-141065555659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2340088811211 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2340088811211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-9141490330471244388389 : Int) * (-2340088811211 : Int) * (30137612081804385893441224048640000 : Int) = (21391899240129305810245069781429079 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (21391899240129305810245069781429079) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-434976380635 : Int) * (23545009438909676479250956288 : Int) = (-12282252990255044138617578125 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.hi) = N3.frac (-12282252990255044138617578125) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((21391899240129305810245069781429079 : Int) * 23545009438909676479250956288 + (-12282252990255044138617578125 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (5670615412602849312814569781429079 : Int) * 30137612081804385893441224048640000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.hi)) = N3.frac (5670615412602849312814569781429079) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt79 : (206881273997 : Int) * 30137612081804385893441224048640000 ≤ (5670615412530352064917177292652301 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5670615412530352064917177292652301 : Int) * 1099511627776 < ((206881273997 : Int)+1) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.lo))) = N3.frac (206881273997) 1099511627776 := root129_rdn_cert (206881273997 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt83 : ((206881274001 : Int)-1) * 30137612081804385893441224048640000 < (5670615412602849312814569781429079 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5670615412602849312814569781429079 : Int) * 1099511627776 ≤ (206881274001 : Int) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.hi))) = N3.frac (206881274001) 1099511627776 := root129_rup_cert (206881274001 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P04.g.lo = N3.frac (206881273997) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (206881273997 : Int) * 1099511627776 = (206881273997 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.lo))) = q11EdgeS005G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P04.g.hi = N3.frac (206881274001) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (206881274001 : Int) * 1099511627776 = (206881274001 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P04AtanValue.hi))) = q11EdgeS005G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P04.l.lo = N3.frac (-141065555659) (2199023255552) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-141065555659 : Int) * 2199023255552 = (-141065555659 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.lo) = q11EdgeS005G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P04.l.hi = N3.frac (-141065555657) (2199023255552) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-141065555657 : Int) * 2199023255552 = (-141065555657 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P04LogValue.hi) = q11EdgeS005G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P04.a.lo = N3.frac (-869952761273) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-869952761273 : Int) * 1099511627776 = (-869952761273 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P04AtanValue.lo = q11EdgeS005G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P04.a.hi = N3.frac (-434976380635) (549755813888) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-434976380635 : Int) * 549755813888 = (-434976380635 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P04AtanValue.hi = q11EdgeS005G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P04_exact : edge (q11EdgeS005G027082X - pinnedEdge 4) q11EdgeS005G027082Y = q11EdgeS005G027082P04 := by
  rw [q11EdgeS005G027082P04U_exact]
  exact q11EdgeS005G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
