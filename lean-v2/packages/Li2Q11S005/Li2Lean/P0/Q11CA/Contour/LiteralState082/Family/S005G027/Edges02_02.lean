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

def q11EdgeS005G027082P02U : Rat := ((-5715240516410134527139 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082P02LogArgument : Rat := ((114308051160005312306104464057799531127525321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082P02AtanArgument : Rat := ((-5715240516410134527139 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082P02U_exact : q11EdgeS005G027082X - pinnedEdge 2 = q11EdgeS005G027082P02U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (16 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-5715240516410134527139 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 2) = N3.frac (-5715240516410134527139) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P02U = N3.frac (-5715240516410134527139) (13704999256244439445000) := by simp only [q11EdgeS005G027082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5715240516410134527139 : Int) * 13704999256244439445000 = (-5715240516410134527139 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 2) = q11EdgeS005G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P02LogArgument_exact : q11EdgeS005G027082P02U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P02LogArgument := by
  have hBridge1 : q11EdgeS005G027082P02U = N3.frac (-5715240516410134527139) (13704999256244439445000) := by simp only [q11EdgeS005G027082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5715240516410134527139 : Int) * (-5715240516410134527139 : Int) * (187827004613660638359783856482271908025000000 : Int) = (32663974160415981189198839057799531127525321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02U * q11EdgeS005G027082P02U) = N3.frac (32663974160415981189198839057799531127525321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02U ^ 2) = (q11EdgeS005G027082P02U * q11EdgeS005G027082P02U) := pow_two q11EdgeS005G027082P02U
  have hBridge8 : (q11EdgeS005G027082P02U ^ 2) = N3.frac (32663974160415981189198839057799531127525321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32663974160415981189198839057799531127525321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P02U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P02LogArgument = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 = (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P02U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P02AtanArgument_exact : q11EdgeS005G027082P02U / q11EdgeS005G027082Y = q11EdgeS005G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P02U = N3.frac (-5715240516410134527139) (13704999256244439445000) := by simp only [q11EdgeS005G027082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5715240516410134527139 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-5715240516410134527139 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02U / q11EdgeS005G027082Y) = N3.frac (-5715240516410134527139) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P02AtanArgument = N3.frac (-5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5715240516410134527139 : Int) * 9035711206075000000000 = (-5715240516410134527139 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P02U / q11EdgeS005G027082Y) = q11EdgeS005G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P02LogK : Int := -1
def q11EdgeS005G027082P02LogDown : Rat := ((669142499809 : Rat) / 549755813888)
def q11EdgeS005G027082P02LogUp : Rat := ((1338284999619 : Rat) / 1099511627776)
def q11EdgeS005G027082P02LogY : Rat := ((119386685921 : Rat) / 1218898313697)
theorem q11EdgeS005G027082P02LogK_exact : logRed q11EdgeS005G027082P02LogArgument = q11EdgeS005G027082P02LogK := by
  have hBridge1 : q11EdgeS005G027082P02LogArgument = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (77486373902600316834804149043283872137369081 : Int) * 114308051160005312306104464057799531127525321 + (-47156778177239514004528192074158517975575646 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P02LogArgument.num = (114308051160005312306104464057799531127525321 : Int) ∧ q11EdgeS005G027082P02LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (77486373902600316834804149043283872137369081) (-47156778177239514004528192074158517975575646) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 114308051160005312306104464057799531127525321 := by decide +kernel
  have hInt6 : (114308051160005312306104464057799531127525321 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 114308051160005312306104464057799531127525321 = 146 := N3.log2 hInt5 hInt6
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
  have hInt22 : (114308051160005312306104464057799531127525321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P02LogArgument / pow2z (-1 : Int)) = N3.frac (114308051160005312306104464057799531127525321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (93913502306830319179891928241135954012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (114308051160005312306104464057799531127525321 : Int) * 3 ≤ (4 : Int) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (93913502306830319179891928241135954012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 93913502306830319179891928241135954012500000 ≤ (114308051160005312306104464057799531127525321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G027082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 114308051160005312306104464057799531127525321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G027082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G027082P02LogDown_exact : rdn (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK) = q11EdgeS005G027082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G027082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G027082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G027082P02LogArgument = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (114308051160005312306104464057799531127525321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK) = N3.frac (114308051160005312306104464057799531127525321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt18 : (1338284999618 : Int) * 93913502306830319179891928241135954012500000 ≤ (114308051160005312306104464057799531127525321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (114308051160005312306104464057799531127525321 : Int) * 1099511627776 < ((1338284999618 : Int)+1) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK)) = N3.frac (1338284999618) 1099511627776 := root129_rdn_cert (1338284999618 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P02LogDown = N3.frac (669142499809) (549755813888) := by simp only [q11EdgeS005G027082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1338284999618 : Int) * 549755813888 = (669142499809 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK)) = q11EdgeS005G027082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G027082P02LogUp_exact : rup (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK) = q11EdgeS005G027082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G027082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G027082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G027082P02LogArgument = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114308051160005312306104464057799531127525321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (114308051160005312306104464057799531127525321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK) = N3.frac (114308051160005312306104464057799531127525321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt25 : ((1338284999619 : Int)-1) * 93913502306830319179891928241135954012500000 < (114308051160005312306104464057799531127525321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (114308051160005312306104464057799531127525321 : Int) * 1099511627776 ≤ (1338284999619 : Int) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK)) = N3.frac (1338284999619) 1099511627776 := root129_rup_cert (1338284999619 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G027082P02LogUp = N3.frac (1338284999619) (1099511627776) := by simp only [q11EdgeS005G027082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1338284999619 : Int) * 1099511627776 = (1338284999619 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G027082P02LogArgument / pow2z q11EdgeS005G027082P02LogK)) = q11EdgeS005G027082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G027082P02LogY_exact : logCoordinate q11EdgeS005G027082P02LogDown = q11EdgeS005G027082P02LogY := by
  have hBridge1 : q11EdgeS005G027082P02LogDown = N3.frac (669142499809) (549755813888) := by simp only [q11EdgeS005G027082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((669142499809 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (119386685921 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P02LogDown - (1 : Rat)) = N3.frac (119386685921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((669142499809 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1218898313697 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P02LogDown + (1 : Rat)) = N3.frac (1218898313697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119386685921 : Int) * 549755813888 * (1218898313697 : Int) = (119386685921 : Int) * 549755813888 * (1218898313697 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P02LogDown - (1 : Rat)) / (q11EdgeS005G027082P02LogDown + (1 : Rat))) = N3.frac (119386685921) (1218898313697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P02LogDown = ((q11EdgeS005G027082P02LogDown - (1 : Rat)) / (q11EdgeS005G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P02LogDown = N3.frac (119386685921) (1218898313697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (119386685921 : Int) * 1218898313697 = (119386685921 : Int) * 1218898313697 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P02LogDown = q11EdgeS005G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P02LogH0 : Rat := ((931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436 : Rat) / 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955)
def q11EdgeS005G027082P02LogH1 : Rat := ((209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641 : Rat) / 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995)
def q11EdgeS005G027082P02LogH2 : Rat := ((84754429722529576745581265205275579980140276611244504958771175927347426336 : Rat) / 420866474603655335745068745333677260259684439731672211619276455135186936555)
def q11EdgeS005G027082P02LogH3 : Rat := ((8154457744753827280806551991899578458249242892605 : Rat) / 56655147598704603378400297039199582615049308765679)
def q11EdgeS005G027082P02LogH4 : Rat := ((610041582127558810831484 : Rat) / 5447614696822430798628633)
def q11EdgeS005G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P02LogP1 : Rat := ((14253180775199499618241 : Rat) / 1485713099133390217807809)
def q11EdgeS005G027082P02LogP2 : Rat := ((203153162210516608871704721131228304739934081 : Rat) / 2207343412936542988768842741786996725261661380481)
def q11EdgeS005G027082P02LogP3 : Rat := ((2895578746039920810693826183849654530867627230535523234947005171521 : Rat) / 3279479022885625992818717496106576053971567062844199051578777572481976129)
def q11EdgeS005G027082P02LogP4 : Rat := ((41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561 : Rat) / 4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361)
def q11EdgeS005G027082P02LogP5 : Rat := ((588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201 : Rat) / 7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049)
def q11EdgeS005G027082P02LogP6 : Rat := ((8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441 : Rat) / 10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641)
theorem q11EdgeS005G027082P02LogH6_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 6 0 = q11EdgeS005G027082P02LogH6 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P02LogH5_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 5 1 = q11EdgeS005G027082P02LogH5 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1485713099133390217807809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH6)) = q11EdgeS005G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 5 0 q11EdgeS005G027082P02LogH6 q11EdgeS005G027082P02LogH5 q11EdgeS005G027082P02LogH6_exact hBridge32
theorem q11EdgeS005G027082P02LogH4_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 4 2 = q11EdgeS005G027082P02LogH4 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH4 = N3.frac (610041582127558810831484) (5447614696822430798628633) := by simp only [q11EdgeS005G027082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16342844090467292395885899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (1 : Int) * (16342844090467292395885899 : Int) = (14253180775199499618241 : Int) * 1485713099133390217807809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH5) = N3.frac (14253180775199499618241) (16342844090467292395885899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16342844090467292395885899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5447614696822430798628633 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16342844090467292395885899 + (14253180775199499618241 : Int) * 9) * (5447614696822430798628633 : Int) = (610041582127558810831484 : Int) * 9 * 16342844090467292395885899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH5)) = N3.frac (610041582127558810831484) (5447614696822430798628633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5447614696822430798628633 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5447614696822430798628633 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (610041582127558810831484 : Int) * 5447614696822430798628633 = (610041582127558810831484 : Int) * 5447614696822430798628633 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH5)) = q11EdgeS005G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 4 1 q11EdgeS005G027082P02LogH5 q11EdgeS005G027082P02LogH4 q11EdgeS005G027082P02LogH5_exact hBridge32
theorem q11EdgeS005G027082P02LogH3_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 3 3 = q11EdgeS005G027082P02LogH3 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH3 = N3.frac (8154457744753827280806551991899578458249242892605) (56655147598704603378400297039199582615049308765679) := by simp only [q11EdgeS005G027082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH4 = N3.frac (610041582127558810831484) (5447614696822430798628633) := by simp only [q11EdgeS005G027082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5447614696822430798628633 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8093592514100657625485756719885654659292758395097 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (610041582127558810831484 : Int) * (8093592514100657625485756719885654659292758395097 : Int) = (8695032950452807902970753144846256993783499644 : Int) * 1485713099133390217807809 * 5447614696822430798628633 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH4) = N3.frac (8695032950452807902970753144846256993783499644) (8093592514100657625485756719885654659292758395097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8093592514100657625485756719885654659292758395097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56655147598704603378400297039199582615049308765679 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8093592514100657625485756719885654659292758395097 + (8695032950452807902970753144846256993783499644 : Int) * 7) * (56655147598704603378400297039199582615049308765679 : Int) = (8154457744753827280806551991899578458249242892605 : Int) * 7 * 8093592514100657625485756719885654659292758395097 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH4)) = N3.frac (8154457744753827280806551991899578458249242892605) (56655147598704603378400297039199582615049308765679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56655147598704603378400297039199582615049308765679 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56655147598704603378400297039199582615049308765679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8154457744753827280806551991899578458249242892605 : Int) * 56655147598704603378400297039199582615049308765679 = (8154457744753827280806551991899578458249242892605 : Int) * 56655147598704603378400297039199582615049308765679 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH4)) = q11EdgeS005G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 3 2 q11EdgeS005G027082P02LogH4 q11EdgeS005G027082P02LogH3 q11EdgeS005G027082P02LogH4_exact hBridge32
theorem q11EdgeS005G027082P02LogH2_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 2 4 = q11EdgeS005G027082P02LogH2 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH2 = N3.frac (84754429722529576745581265205275579980140276611244504958771175927347426336) (420866474603655335745068745333677260259684439731672211619276455135186936555) := by simp only [q11EdgeS005G027082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH3 = N3.frac (8154457744753827280806551991899578458249242892605) (56655147598704603378400297039199582615049308765679) := by simp only [q11EdgeS005G027082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56655147598704603378400297039199582615049308765679 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84173294920731067149013749066735452051936887946334442323855291027037387311 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (8154457744753827280806551991899578458249242892605 : Int) * (84173294920731067149013749066735452051936887946334442323855291027037387311 : Int) = (116226960359701919313503227708025585640677732982012526983176980062007805 : Int) * 1485713099133390217807809 * 56655147598704603378400297039199582615049308765679 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH3) = N3.frac (116226960359701919313503227708025585640677732982012526983176980062007805) (84173294920731067149013749066735452051936887946334442323855291027037387311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84173294920731067149013749066735452051936887946334442323855291027037387311 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (420866474603655335745068745333677260259684439731672211619276455135186936555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84173294920731067149013749066735452051936887946334442323855291027037387311 + (116226960359701919313503227708025585640677732982012526983176980062007805 : Int) * 5) * (420866474603655335745068745333677260259684439731672211619276455135186936555 : Int) = (84754429722529576745581265205275579980140276611244504958771175927347426336 : Int) * 5 * 84173294920731067149013749066735452051936887946334442323855291027037387311 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH3)) = N3.frac (84754429722529576745581265205275579980140276611244504958771175927347426336) (420866474603655335745068745333677260259684439731672211619276455135186936555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420866474603655335745068745333677260259684439731672211619276455135186936555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (420866474603655335745068745333677260259684439731672211619276455135186936555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84754429722529576745581265205275579980140276611244504958771175927347426336 : Int) * 420866474603655335745068745333677260259684439731672211619276455135186936555 = (84754429722529576745581265205275579980140276611244504958771175927347426336 : Int) * 420866474603655335745068745333677260259684439731672211619276455135186936555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH3)) = q11EdgeS005G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 2 3 q11EdgeS005G027082P02LogH3 q11EdgeS005G027082P02LogH2 q11EdgeS005G027082P02LogH3_exact hBridge32
theorem q11EdgeS005G027082P02LogH1_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 1 5 = q11EdgeS005G027082P02LogH1 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH1 = N3.frac (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641) (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995) := by simp only [q11EdgeS005G027082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH2 = N3.frac (84754429722529576745581265205275579980140276611244504958771175927347426336) (420866474603655335745068745333677260259684439731672211619276455135186936555) := by simp only [q11EdgeS005G027082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (420866474603655335745068745333677260259684439731672211619276455135186936555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (84754429722529576745581265205275579980140276611244504958771175927347426336 : Int) * (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) = (1208020208334155624012884269541585098742004527103810174448320912258995014839984351105805869394976 : Int) * 1485713099133390217807809 * 420866474603655335745068745333677260259684439731672211619276455135186936555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH2) = N3.frac (1208020208334155624012884269541585098742004527103810174448320912258995014839984351105805869394976) (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 + (1208020208334155624012884269541585098742004527103810174448320912258995014839984351105805869394976 : Int) * 3) * (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) = (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641 : Int) * 3 * 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH2)) = N3.frac (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641) (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641 : Int) * 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 = (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641 : Int) * 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH2)) = q11EdgeS005G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 1 4 q11EdgeS005G027082P02LogH2 q11EdgeS005G027082P02LogH1 q11EdgeS005G027082P02LogH2_exact hBridge32
theorem q11EdgeS005G027082P02LogH0_exact : hsum (q11EdgeS005G027082P02LogY ^ 2) 0 6 = q11EdgeS005G027082P02LogH0 := by
  have hBridge1 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge8 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P02LogH0 = N3.frac (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436) (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955) := by simp only [q11EdgeS005G027082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P02LogH1 = N3.frac (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641) (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995) := by simp only [q11EdgeS005G027082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14253180775199499618241 : Int) * (209636964976581167728372170872570325478445504183463386066950199563125879275798276915751441358247641 : Int) * (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) = (2987993558975377519575114478393094575218318336904297400964581161241116944678781301209863948441133179860917677896238819481 : Int) * 1485713099133390217807809 * 625286834304741036313077859809086221139110498969078727677505635952600652782874877693936906466557995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH1) = N3.frac (2987993558975377519575114478393094575218318336904297400964581161241116944678781301209863948441133179860917677896238819481) (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 + (2987993558975377519575114478393094575218318336904297400964581161241116944678781301209863948441133179860917677896238819481 : Int) * 1) * (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) = (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436 : Int) * 1 * 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH1)) = N3.frac (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436) (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436 : Int) * 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 = (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436 : Int) * 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P02LogY ^ 2) * q11EdgeS005G027082P02LogH1)) = q11EdgeS005G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 0 5 q11EdgeS005G027082P02LogH1 q11EdgeS005G027082P02LogH0 q11EdgeS005G027082P02LogH1_exact hBridge32
theorem q11EdgeS005G027082P02LogP0_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P02LogP0 := by
  have hBridge1 : q11EdgeS005G027082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P02LogP1_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P02LogP1 := by
  have hBridge1 : q11EdgeS005G027082P02LogP1 = N3.frac (14253180775199499618241) (1485713099133390217807809) := by simp only [q11EdgeS005G027082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14253180775199499618241 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP0 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14253180775199499618241 : Int) * 1485713099133390217807809 = (14253180775199499618241 : Int) * 1485713099133390217807809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP0 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 0 q11EdgeS005G027082P02LogP0 q11EdgeS005G027082P02LogP1 q11EdgeS005G027082P02LogP0_exact hBridge19
theorem q11EdgeS005G027082P02LogP2_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P02LogP2 := by
  have hBridge1 : q11EdgeS005G027082P02LogP2 = N3.frac (203153162210516608871704721131228304739934081) (2207343412936542988768842741786996725261661380481) := by simp only [q11EdgeS005G027082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP1 = N3.frac (14253180775199499618241) (1485713099133390217807809) := by simp only [q11EdgeS005G027082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2207343412936542988768842741786996725261661380481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14253180775199499618241 : Int) * (14253180775199499618241 : Int) * (2207343412936542988768842741786996725261661380481 : Int) = (203153162210516608871704721131228304739934081 : Int) * 1485713099133390217807809 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP1 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (203153162210516608871704721131228304739934081) (2207343412936542988768842741786996725261661380481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2207343412936542988768842741786996725261661380481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2207343412936542988768842741786996725261661380481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (203153162210516608871704721131228304739934081 : Int) * 2207343412936542988768842741786996725261661380481 = (203153162210516608871704721131228304739934081 : Int) * 2207343412936542988768842741786996725261661380481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP1 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 1 q11EdgeS005G027082P02LogP1 q11EdgeS005G027082P02LogP2 q11EdgeS005G027082P02LogP1_exact hBridge19
theorem q11EdgeS005G027082P02LogP3_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P02LogP3 := by
  have hBridge1 : q11EdgeS005G027082P02LogP3 = N3.frac (2895578746039920810693826183849654530867627230535523234947005171521) (3279479022885625992818717496106576053971567062844199051578777572481976129) := by simp only [q11EdgeS005G027082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP2 = N3.frac (203153162210516608871704721131228304739934081) (2207343412936542988768842741786996725261661380481) := by simp only [q11EdgeS005G027082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (2207343412936542988768842741786996725261661380481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3279479022885625992818717496106576053971567062844199051578777572481976129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203153162210516608871704721131228304739934081 : Int) * (14253180775199499618241 : Int) * (3279479022885625992818717496106576053971567062844199051578777572481976129 : Int) = (2895578746039920810693826183849654530867627230535523234947005171521 : Int) * 2207343412936542988768842741786996725261661380481 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP2 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (2895578746039920810693826183849654530867627230535523234947005171521) (3279479022885625992818717496106576053971567062844199051578777572481976129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3279479022885625992818717496106576053971567062844199051578777572481976129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3279479022885625992818717496106576053971567062844199051578777572481976129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2895578746039920810693826183849654530867627230535523234947005171521 : Int) * 3279479022885625992818717496106576053971567062844199051578777572481976129 = (2895578746039920810693826183849654530867627230535523234947005171521 : Int) * 3279479022885625992818717496106576053971567062844199051578777572481976129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP2 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 2 q11EdgeS005G027082P02LogP2 q11EdgeS005G027082P02LogP3 q11EdgeS005G027082P02LogP2_exact hBridge19
theorem q11EdgeS005G027082P02LogP4_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P02LogP4 := by
  have hBridge1 : q11EdgeS005G027082P02LogP4 = N3.frac (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561) (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361) := by simp only [q11EdgeS005G027082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP3 = N3.frac (2895578746039920810693826183849654530867627230535523234947005171521) (3279479022885625992818717496106576053971567062844199051578777572481976129) := by simp only [q11EdgeS005G027082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (3279479022885625992818717496106576053971567062844199051578777572481976129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2895578746039920810693826183849654530867627230535523234947005171521 : Int) * (14253180775199499618241 : Int) * (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 : Int) = (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561 : Int) * 3279479022885625992818717496106576053971567062844199051578777572481976129 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP3 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561) (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561 : Int) * 4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 = (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561 : Int) * 4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP3 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 3 q11EdgeS005G027082P02LogP3 q11EdgeS005G027082P02LogP4 q11EdgeS005G027082P02LogP3_exact hBridge19
theorem q11EdgeS005G027082P02LogP5_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P02LogP5 := by
  have hBridge1 : q11EdgeS005G027082P02LogP5 = N3.frac (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201) (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049) := by simp only [q11EdgeS005G027082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP4 = N3.frac (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561) (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361) := by simp only [q11EdgeS005G027082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41271207316132473535925375467116801003767724470783240309909795237909807590359692225314561 : Int) * (14253180775199499618241 : Int) * (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 : Int) = (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201 : Int) * 4872364942634345737504502803707165359525536355603210865019524435994290800905518527485222647791361 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP4 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201) (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201 : Int) * 7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 = (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201 : Int) * 7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP4 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 4 q11EdgeS005G027082P02LogP4 q11EdgeS005G027082P02LogP5 q11EdgeS005G027082P02LogP4_exact hBridge19
theorem q11EdgeS005G027082P02LogP6_exact : (q11EdgeS005G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P02LogP6 := by
  have hBridge1 : q11EdgeS005G027082P02LogP6 = N3.frac (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441) (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641) := by simp only [q11EdgeS005G027082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P02LogP5 = N3.frac (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201) (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049) := by simp only [q11EdgeS005G027082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge10 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge9.trans hBridge8
  have hInt11 : (7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (588245978687572309259361428113565980550757221841673556611969865669250587409973326945836991883589285675638507201 : Int) * (14253180775199499618241 : Int) * (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 : Int) = (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441 : Int) * 7238936419030156850442383568473220198137515885642288282046893806372491171535168013481989787222548786189253436405028538049 * 1485713099133390217807809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P02LogP5 * (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441) (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441 : Int) * 10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 = (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441 : Int) * 10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P02LogP5 * (q11EdgeS005G027082P02LogY ^ 2)) = q11EdgeS005G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02LogY ^ 2) 5 q11EdgeS005G027082P02LogP5 q11EdgeS005G027082P02LogP6 q11EdgeS005G027082P02LogP5_exact hBridge19
def q11EdgeS005G027082P02LogPositive : QI := ⟨((-546044240653 : Rat) / 1099511627776), ((-273022120325 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P02LogPositive_exact : logPos q11EdgeS005G027082P02LogArgument q11EdgeS005G027082P02LogK = q11EdgeS005G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P02LogArgument q11EdgeS005G027082P02LogK q11EdgeS005G027082P02LogDown q11EdgeS005G027082P02LogUp q11EdgeS005G027082P02LogY q11EdgeS005G027082P02LogH0 q11EdgeS005G027082P02LogP6 q11EdgeS005G027082P02LogPositive
    q11EdgeS005G027082P02LogDown_exact q11EdgeS005G027082P02LogUp_exact q11EdgeS005G027082P02LogY_exact q11EdgeS005G027082P02LogH0_exact q11EdgeS005G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02LogDown = N3.frac (669142499809) (549755813888) := by simp only [q11EdgeS005G027082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P02LogUp = N3.frac (1338284999619) (1099511627776) := by simp only [q11EdgeS005G027082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P02LogY = N3.frac (119386685921) (1218898313697) := by simp only [q11EdgeS005G027082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P02LogH0 = N3.frac (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436) (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955) := by simp only [q11EdgeS005G027082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P02LogP6 = N3.frac (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441) (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641) := by simp only [q11EdgeS005G027082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (669142499809 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1218898313697 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1218898313697 ≤ (119386685921 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G027082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119386685921 : Int) * (931984834001178839993014339099123020002866190327664626930315952979044150625025343031398553308668227407481775349874901202436 : Int) * (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) = (111266580660034059913997116736076390075623186384438704892751269031604948305462116471154865125235749032288830799226994716496131972103556 : Int) * 1218898313697 * 928996840442203462473439224620729925427647871990760329529351371817803033680346561730188689360227094227620857671978662382955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0) = N3.frac (111266580660034059913997116736076390075623186384438704892751269031604948305462116471154865125235749032288830799226994716496131972103556) (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (111266580660034059913997116736076390075623186384438704892751269031604948305462116471154865125235749032288830799226994716496131972103556 : Int) * (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) = (222533161320068119827994233472152780151246372768877409785502538063209896610924232942309730250471498064577661598453989432992263944207112 : Int) * 1 * 1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) = N3.frac (222533161320068119827994233472152780151246372768877409785502538063209896610924232942309730250471498064577661598453989432992263944207112) (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (13109230229999940800826125025674289369253867670012901081839854286522650725655765907767775275264309132667701821403061629876982279031015513527585244802030407777 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119386685921 : Int) * (8384376274518120217937858893873148545044173723959192527608490645724927670701300411048047958680693002952985534692120032715518629453441 : Int) * (13109230229999940800826125025674289369253867670012901081839854286522650725655765907767775275264309132667701821403061629876982279031015513527585244802030407777 : Int) = (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 1218898313697 * 10754982661546860214358146754007904744479171383602463503835317248773183430651656875829616832697237640920196421407045399821036289641458564925824641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) = N3.frac (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161) (13109230229999940800826125025674289369253867670012901081839854286522650725655765907767775275264309132667701821403061629876982279031015513527585244802030407777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1218898313697 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (119386685921 : Int) * (119386685921 : Int) * (1485713099133390217807809 : Int) = (14253180775199499618241 : Int) * 1218898313697 * 1218898313697 := by decide +kernel
  have hBridge36 : (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) = N3.frac (14253180775199499618241) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G027082P02LogY ^ 2) = (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogY) := pow_two q11EdgeS005G027082P02LogY
  have hBridge38 : (q11EdgeS005G027082P02LogY ^ 2) = N3.frac (14253180775199499618241) (1485713099133390217807809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1485713099133390217807809 - (14253180775199499618241 : Int) * 1) * (1485713099133390217807809 : Int) = (1471459918358190718189568 : Int) * 1 * 1485713099133390217807809 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2)) = N3.frac (1471459918358190718189568) (1485713099133390217807809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (13109230229999940800826125025674289369253867670012901081839854286522650725655765907767775275264309132667701821403061629876982279031015513527585244802030407777 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1485713099133390217807809 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12983466898976685366243486423648386279670823682448918776888699826058968508305293942243604786819591792418592364095204776009367978989154799523227267239094779904 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1471459918358190718189568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 1485713099133390217807809 * (12983466898976685366243486423648386279670823682448918776888699826058968508305293942243604786819591792418592364095204776009367978989154799523227267239094779904 : Int) = (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 13109230229999940800826125025674289369253867670012901081839854286522650725655765907767775275264309132667701821403061629876982279031015513527585244802030407777 * (1471459918358190718189568 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))) = N3.frac (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161) (12983466898976685366243486423648386279670823682448918776888699826058968508305293942243604786819591792418592364095204776009367978989154799523227267239094779904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12983466898976685366243486423648386279670823682448918776888699826058968508305293942243604786819591792418592364095204776009367978989154799523227267239094779904 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * (6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 : Int) = (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 1 * 12983466898976685366243486423648386279670823682448918776888699826058968508305293942243604786819591792418592364095204776009367978989154799523227267239094779904 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2)))) = N3.frac (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161) (6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G027082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G027082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G027082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G027082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1338284999619 : Int) * 549755813888 - (669142499809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1338284999618 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (669142499809 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1338284999618 : Int) = (1 : Int) * 1099511627776 * (669142499809 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) / q11EdgeS005G027082P02LogDown) = N3.frac (1) (1338284999618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((222533161320068119827994233472152780151246372768877409785502538063209896610924232942309730250471498064577661598453989432992263944207112 : Int) * 6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 - (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635) * (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) = (70167563011662985990114190488960207336267149415005472701019915926538848397145859243301378879708047299777800927977052085544392955358057531150644445418188372777 : Int) * 1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 * 6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) = N3.frac (70167563011662985990114190488960207336267149415005472701019915926538848397145859243301378879708047299777800927977052085544392955358057531150644445418188372777) (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G027082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((70167563011662985990114190488960207336267149415005472701019915926538848397145859243301378879708047299777800927977052085544392955358057531150644445418188372777 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) * (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Int) = (-16910305743085033587366851109552236122090470171285783685910606783920716041264991531146822977444575747198420493799602802923258695435699030166000240425139586715122578200176423 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogK : Rat) * L2.hi)) = N3.frac (-16910305743085033587366851109552236122090470171285783685910606783920716041264991531146822977444575747198420493799602802923258695435699030166000240425139586715122578200176423) (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((222533161320068119827994233472152780151246372768877409785502538063209896610924232942309730250471498064577661598453989432992263944207112 : Int) * 6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 + (1000982896929378894082267230058050056562566889453277070914364993974028421182458265980061500083157081070170409559544383779439867357182340559704161 : Int) * 1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635) * (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) = (70167563011773094108776422167309256731573534921227355058859776404339428546483002369631449288965854064786948206894770830595942837573795916559934502879755830487 : Int) * 1132352682244842772199849691542222910493024552750648284028210420774913767276265319823478908158803370935017386096639636747949537135834635 * 6491733449488342683121743211824193139835411841224459388444349913029484254152646971121802393409795896209296182047602388004683989494577399761613633619547389952 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) = N3.frac (70167563011773094108776422167309256731573534921227355058859776404339428546483002369631449288965854064786948206894770830595942837573795916559934502879755830487) (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1338284999618 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((70167563011773094108776422167309256731573534921227355058859776404339428546483002369631449288965854064786948206894770830595942837573795916559934502879755830487 : Int) * 1338284999618 + (1 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) * (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) = (70167563012039887310391753618075537823301417995259417725293004905698954008350960510395154772613533465206853014355001593447223605683314347118476067240300578007 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 * 1338284999618 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) / q11EdgeS005G027082P02LogDown)) = N3.frac (70167563012039887310391753618075537823301417995259417725293004905698954008350960510395154772613533465206853014355001593447223605683314347118476067240300578007) (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G027082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((70167563012039887310391753618075537823301417995259417725293004905698954008350960510395154772613533465206853014355001593447223605683314347118476067240300578007 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360) * (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Int) = (-16910305743049089476435968801656843767639675526271566724339482074750617652824903210194369600018058093843704076676238518198609081069370318913016265849685450608928201269074137 : Int) * 357045339721858847571695876650330622690947651267345266364439245216621633978395583411699131637538774291511290012618131340257619422201756986888749849075106447360 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) / q11EdgeS005G027082P02LogDown)) + ((q11EdgeS005G027082P02LogK : Rat) * L2.lo)) = N3.frac (-16910305743049089476435968801656843767639675526271566724339482074750617652824903210194369600018058093843704076676238518198609081069370318913016265849685450608928201269074137) (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-546044240653 : Int) * 34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 ≤ (-16910305743085033587366851109552236122090470171285783685910606783920716041264991531146822977444575747198420493799602802923258695435699030166000240425139586715122578200176423 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-16910305743085033587366851109552236122090470171285783685910606783920716041264991531146822977444575747198420493799602802923258695435699030166000240425139586715122578200176423 : Int) * 1099511627776 < ((-546044240653 : Int)+1) * 34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogK : Rat) * L2.hi))) = N3.frac (-546044240653) 1099511627776 := root129_rdn_cert (-546044240653 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-546044240650 : Int)-1) * 34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 < (-16910305743049089476435968801656843767639675526271566724339482074750617652824903210194369600018058093843704076676238518198609081069370318913016265849685450608928201269074137 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-16910305743049089476435968801656843767639675526271566724339482074750617652824903210194369600018058093843704076676238518198609081069370318913016265849685450608928201269074137 : Int) * 1099511627776 ≤ (-546044240650 : Int) * 34050497028528103596849048295052587765784039618238951336330341836607135198440130559129632152322652272368554116498768934274446432323623369873881325633536000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) / q11EdgeS005G027082P02LogDown)) + ((q11EdgeS005G027082P02LogK : Rat) * L2.lo))) = N3.frac (-546044240650) 1099511627776 := root129_rup_cert (-546044240650 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G027082P02LogPositive.lo = N3.frac (-546044240653) (1099511627776) := by simp only [q11EdgeS005G027082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G027082P02LogPositive.hi = N3.frac (-273022120325) (549755813888) := by simp only [q11EdgeS005G027082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-546044240653 : Int) * 1099511627776 = (-546044240653 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogK : Rat) * L2.hi))) = q11EdgeS005G027082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-546044240650 : Int) * 549755813888 = (-273022120325 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P02LogY * q11EdgeS005G027082P02LogP6) / ((1 : Rat) - (q11EdgeS005G027082P02LogY ^ 2))))) + ((q11EdgeS005G027082P02LogUp - q11EdgeS005G027082P02LogDown) / q11EdgeS005G027082P02LogDown)) + ((q11EdgeS005G027082P02LogK : Rat) * L2.lo))) = q11EdgeS005G027082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G027082P02LogValue : QI := ⟨((-546044240653 : Rat) / 1099511627776), ((-273022120325 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P02LogValue_exact : logI q11EdgeS005G027082P02LogArgument = q11EdgeS005G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P02LogArgument q11EdgeS005G027082P02LogK q11EdgeS005G027082P02LogPositive q11EdgeS005G027082P02LogValue q11EdgeS005G027082P02LogK_exact q11EdgeS005G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02LogArgument = N3.frac (114308051160005312306104464057799531127525321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (114308051160005312306104464057799531127525321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P02LogPositive.lo = N3.frac (-546044240653) (1099511627776) := by simp only [q11EdgeS005G027082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P02LogPositive.hi = N3.frac (-273022120325) (549755813888) := by simp only [q11EdgeS005G027082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P02LogValue.lo = N3.frac (-546044240653) (1099511627776) := by simp only [q11EdgeS005G027082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P02LogValue.hi = N3.frac (-273022120325) (549755813888) := by simp only [q11EdgeS005G027082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-546044240653 : Int) * 1099511627776 = (-546044240653 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P02LogPositive.lo = q11EdgeS005G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-273022120325 : Int) * 549755813888 = (-273022120325 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P02LogPositive.hi = q11EdgeS005G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P02AtanMagnitude : Rat := ((5715240516410134527139 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P02AtanReduced : Rat := ((5715240516410134527139 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P02AtanRatio : Rat := ((-4246171552584461891444 : Rat) / 53288566373530403581417)
def q11EdgeS005G027082P02AtanDown : Rat := ((-87611945927 : Rat) / 1099511627776)
def q11EdgeS005G027082P02AtanUp : Rat := ((-43805972963 : Rat) / 549755813888)
def q11EdgeS005G027082P02AtanIndex : Nat := 3
theorem q11EdgeS005G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P02AtanArgument = q11EdgeS005G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P02AtanArgument = N3.frac (-5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5715240516410134527139 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P02AtanArgument) = N3.frac (5715240516410134527139) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5715240516410134527139) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082P02AtanMagnitude = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5715240516410134527139 : Int) * 9035711206075000000000 = (5715240516410134527139 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P02AtanArgument) = q11EdgeS005G027082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P02AtanMagnitude = q11EdgeS005G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P02AtanMagnitude = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5715240516410134527139 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082P02AtanReduced = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5715240516410134527139 : Int) * 9035711206075000000000 = (5715240516410134527139 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P02AtanMagnitude = q11EdgeS005G027082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082P02AtanIndex_exact : atIdx q11EdgeS005G027082P02AtanReduced = q11EdgeS005G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P02AtanReduced = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9035711206075000000000 ≤ (5715240516410134527139 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9035711206075000000000 ≤ (5715240516410134527139 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9035711206075000000000 ≤ (5715240516410134527139 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P02AtanIndex]
theorem q11EdgeS005G027082P02AtanRatio_exact : (q11EdgeS005G027082P02AtanReduced - (q11EdgeS005G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P02AtanReduced * ((q11EdgeS005G027082P02AtanIndex : Rat) / 4)) = q11EdgeS005G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P02AtanReduced = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5715240516410134527139 : Int) * 4 - (3 : Int) * 9035711206075000000000) * (9035711206075000000000 : Int) = (-1061542888146115472861 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P02AtanReduced - ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1061542888146115472861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5715240516410134527139 : Int) * (3 : Int) * (36142844824300000000000 : Int) = (17145721549230403581417 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P02AtanReduced * ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (17145721549230403581417) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36142844824300000000000 + (17145721549230403581417 : Int) * 1) * (36142844824300000000000 : Int) = (53288566373530403581417 : Int) * 1 * 36142844824300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P02AtanReduced * ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (53288566373530403581417) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53288566373530403581417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53288566373530403581417 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1061542888146115472861 : Int) * 36142844824300000000000 * (53288566373530403581417 : Int) = (-4246171552584461891444 : Int) * 9035711206075000000000 * (53288566373530403581417 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P02AtanReduced - ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P02AtanReduced * ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4246171552584461891444) (53288566373530403581417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P02AtanRatio = N3.frac (-4246171552584461891444) (53288566373530403581417) := by simp only [q11EdgeS005G027082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (53288566373530403581417 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (53288566373530403581417 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4246171552584461891444 : Int) * 53288566373530403581417 = (-4246171552584461891444 : Int) * 53288566373530403581417 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P02AtanReduced - ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P02AtanReduced * ((q11EdgeS005G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P02AtanDown_exact : rdn q11EdgeS005G027082P02AtanRatio = q11EdgeS005G027082P02AtanDown := by
  have hBridge1 : q11EdgeS005G027082P02AtanRatio = N3.frac (-4246171552584461891444) (53288566373530403581417) := by simp only [q11EdgeS005G027082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (53288566373530403581417 : Nat) := by decide +kernel
  have hInt3 : (-87611945927 : Int) * 53288566373530403581417 ≤ (-4246171552584461891444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4246171552584461891444 : Int) * 1099511627776 < ((-87611945927 : Int)+1) * 53288566373530403581417 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P02AtanRatio) = N3.frac (-87611945927) 1099511627776 := root129_rdn_cert (-87611945927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87611945927 : Int) * 1099511627776 = (-87611945927 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P02AtanRatio) = q11EdgeS005G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P02AtanUp_exact : rup q11EdgeS005G027082P02AtanRatio = q11EdgeS005G027082P02AtanUp := by
  have hBridge1 : q11EdgeS005G027082P02AtanRatio = N3.frac (-4246171552584461891444) (53288566373530403581417) := by simp only [q11EdgeS005G027082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (53288566373530403581417 : Nat) := by decide +kernel
  have hInt3 : ((-87611945926 : Int)-1) * 53288566373530403581417 < (-4246171552584461891444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4246171552584461891444 : Int) * 1099511627776 ≤ (-87611945926 : Int) * 53288566373530403581417 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P02AtanRatio) = N3.frac (-87611945926) 1099511627776 := root129_rup_cert (-87611945926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P02AtanUp = N3.frac (-43805972963) (549755813888) := by simp only [q11EdgeS005G027082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87611945926 : Int) * 549755813888 = (-43805972963 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P02AtanRatio) = q11EdgeS005G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P02AtanH0 : Rat := ((811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G027082P02AtanH1 : Rat := ((223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G027082P02AtanH2 : Rat := ((110809022890602100820413814517251891855895504336210844381221578192868031583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G027082P02AtanH3 : Rat := ((13088895420818493561210182160398287580515795354109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G027082P02AtanH4 : Rat := ((1202645576194443706796725 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P02AtanP1 : Rat := ((7675853069115571889329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082P02AtanP2 : Rat := ((58918720338650944443805622863005074624070241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082P02AtanP3 : Rat := ((452251440339795919055118756644874899520854715264238061172374358289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082P02AtanP4 : Rat := ((3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082P02AtanP5 : Rat := ((26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082P02AtanP6 : Rat := ((204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082P02AtanH6_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 6 0 = q11EdgeS005G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P02AtanH5_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 5 1 = q11EdgeS005G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7675853069115571889329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH6)) = q11EdgeS005G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 5 0 q11EdgeS005G027082P02AtanH6 q11EdgeS005G027082P02AtanH5 q11EdgeS005G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_79588a2027544ea3 : q11EdgeS005G027082P02AtanH4 = N3.frac (1202645576194443706796725) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanH4_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 4 2 = q11EdgeS005G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH4 = N3.frac (1202645576194443706796725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79588a2027544ea3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7675853069115571889329 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-697804824465051989939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH5) = N3.frac (-697804824465051989939) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-697804824465051989939 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202645576194443706796725 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH5)) = N3.frac (1202645576194443706796725) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202645576194443706796725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202645576194443706796725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH5)) = q11EdgeS005G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 4 1 q11EdgeS005G027082P02AtanH5 q11EdgeS005G027082P02AtanH4 q11EdgeS005G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_955b01cddb0d1e15 : q11EdgeS005G027082P02AtanH3 = N3.frac (13088895420818493561210182160398287580515795354109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanH3_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 3 3 = q11EdgeS005G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH3 = N3.frac (13088895420818493561210182160398287580515795354109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_955b01cddb0d1e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH4 = N3.frac (1202645576194443706796725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79588a2027544ea3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7675853069115571889329 : Int) * (1202645576194443706796725 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9231330737090386088997333435465656626799647525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH4) = N3.frac (-9231330737090386088997333435465656626799647525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9231330737090386088997333435465656626799647525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13088895420818493561210182160398287580515795354109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH4)) = N3.frac (13088895420818493561210182160398287580515795354109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13088895420818493561210182160398287580515795354109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13088895420818493561210182160398287580515795354109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH4)) = q11EdgeS005G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 3 2 q11EdgeS005G027082P02AtanH4 q11EdgeS005G027082P02AtanH3 q11EdgeS005G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e57901c1b4ff817 : q11EdgeS005G027082P02AtanH2 = N3.frac (110809022890602100820413814517251891855895504336210844381221578192868031583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanH2_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 2 4 = q11EdgeS005G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH2 = N3.frac (110809022890602100820413814517251891855895504336210844381221578192868031583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e57901c1b4ff817
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH3 = N3.frac (13088895420818493561210182160398287580515795354109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_955b01cddb0d1e15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7675853069115571889329 : Int) * (13088895420818493561210182160398287580515795354109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-100468438087222388666785605910394928247196233390629996087922497713402861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH3) = N3.frac (-100468438087222388666785605910394928247196233390629996087922497713402861) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-100468438087222388666785605910394928247196233390629996087922497713402861 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110809022890602100820413814517251891855895504336210844381221578192868031583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH3)) = N3.frac (110809022890602100820413814517251891855895504336210844381221578192868031583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110809022890602100820413814517251891855895504336210844381221578192868031583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110809022890602100820413814517251891855895504336210844381221578192868031583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH3)) = q11EdgeS005G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 2 3 q11EdgeS005G027082P02AtanH3 q11EdgeS005G027082P02AtanH2 q11EdgeS005G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7867f3415a0c8efe : q11EdgeS005G027082P02AtanH1 = N3.frac (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanH1_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 1 5 = q11EdgeS005G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH1 = N3.frac (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7867f3415a0c8efe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH2 = N3.frac (110809022890602100820413814517251891855895504336210844381221578192868031583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e57901c1b4ff817
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7675853069115571889329 : Int) * (110809022890602100820413814517251891855895504336210844381221578192868031583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-850553778440525794970388089682436453023502181909192249318014256254785735859092342190212552677807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH2) = N3.frac (-850553778440525794970388089682436453023502181909192249318014256254785735859092342190212552677807) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-850553778440525794970388089682436453023502181909192249318014256254785735859092342190212552677807 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH2)) = N3.frac (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH2)) = q11EdgeS005G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 1 4 q11EdgeS005G027082P02AtanH2 q11EdgeS005G027082P02AtanH1 q11EdgeS005G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_95a08dd63ea39577 : q11EdgeS005G027082P02AtanH0 = N3.frac (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanH0_exact : hsum (-q11EdgeS005G027082P02AtanDown ^ 2) 0 6 = q11EdgeS005G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge8 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (-7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P02AtanH0 = N3.frac (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95a08dd63ea39577
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P02AtanH1 = N3.frac (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7867f3415a0c8efe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7675853069115571889329 : Int) * (223428084993255032856506891058120535580260472665539348595121354565078285471108165410220806575662673 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1715001151922091494163145132716887643556561011173994889598018031093723434577783518831691003641233974198809038908792316417 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH1) = N3.frac (-1715001151922091494163145132716887643556561011173994889598018031093723434577783518831691003641233974198809038908792316417) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1715001151922091494163145132716887643556561011173994889598018031093723434577783518831691003641233974198809038908792316417 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH1)) = N3.frac (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P02AtanDown ^ 2)) * q11EdgeS005G027082P02AtanH1)) = q11EdgeS005G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P02AtanDown ^ 2) 0 5 q11EdgeS005G027082P02AtanH1 q11EdgeS005G027082P02AtanH0 q11EdgeS005G027082P02AtanH1_exact hBridge33
theorem q11EdgeS005G027082P02AtanP0_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a54ed851768146e : q11EdgeS005G027082P02AtanP1 = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP1_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP1 = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a54ed851768146e
  have hBridge2 : q11EdgeS005G027082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP0 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7675853069115571889329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7675853069115571889329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP0 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 0 q11EdgeS005G027082P02AtanP0 q11EdgeS005G027082P02AtanP1 q11EdgeS005G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1773769a497220bf : q11EdgeS005G027082P02AtanP2 = N3.frac (58918720338650944443805622863005074624070241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP2_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP2 = N3.frac (58918720338650944443805622863005074624070241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1773769a497220bf
  have hBridge2 : q11EdgeS005G027082P02AtanP1 = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a54ed851768146e
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7675853069115571889329 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58918720338650944443805622863005074624070241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP1 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (58918720338650944443805622863005074624070241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58918720338650944443805622863005074624070241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58918720338650944443805622863005074624070241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP1 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 1 q11EdgeS005G027082P02AtanP1 q11EdgeS005G027082P02AtanP2 q11EdgeS005G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30e708656d13c7e0 : q11EdgeS005G027082P02AtanP3 = N3.frac (452251440339795919055118756644874899520854715264238061172374358289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP3_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP3 = N3.frac (452251440339795919055118756644874899520854715264238061172374358289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30e708656d13c7e0
  have hBridge2 : q11EdgeS005G027082P02AtanP2 = N3.frac (58918720338650944443805622863005074624070241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1773769a497220bf
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58918720338650944443805622863005074624070241 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (452251440339795919055118756644874899520854715264238061172374358289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP2 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (452251440339795919055118756644874899520854715264238061172374358289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452251440339795919055118756644874899520854715264238061172374358289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (452251440339795919055118756644874899520854715264238061172374358289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP2 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 2 q11EdgeS005G027082P02AtanP2 q11EdgeS005G027082P02AtanP3 q11EdgeS005G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf539c4ff43d8d3c : q11EdgeS005G027082P02AtanP4 = N3.frac (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP4_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP4 = N3.frac (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf539c4ff43d8d3c
  have hBridge2 : q11EdgeS005G027082P02AtanP3 = N3.frac (452251440339795919055118756644874899520854715264238061172374358289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30e708656d13c7e0
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452251440339795919055118756644874899520854715264238061172374358289 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP3 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP3 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 3 q11EdgeS005G027082P02AtanP3 q11EdgeS005G027082P02AtanP4 q11EdgeS005G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6a18c871def399a : q11EdgeS005G027082P02AtanP5 = N3.frac (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP5_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP5 = N3.frac (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6a18c871def399a
  have hBridge2 : q11EdgeS005G027082P02AtanP4 = N3.frac (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf539c4ff43d8d3c
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3471415606344160461524740628463511167802132860906597084076585784286849420269333701798081 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP4 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP4 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 4 q11EdgeS005G027082P02AtanP4 q11EdgeS005G027082P02AtanP5 q11EdgeS005G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c797c0f30887ddba : q11EdgeS005G027082P02AtanP6 = N3.frac (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanP6_exact : (q11EdgeS005G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P02AtanP6 = N3.frac (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c797c0f30887ddba
  have hBridge2 : q11EdgeS005G027082P02AtanP5 = N3.frac (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6a18c871def399a
  have hBridge3 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87611945927 : Int) * (-87611945927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7675853069115571889329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P02AtanDown ^ 2) = (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanDown) := pow_two q11EdgeS005G027082P02AtanDown
  have hBridge10 : (q11EdgeS005G027082P02AtanDown ^ 2) = N3.frac (7675853069115571889329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26646076136132518009094507515565385838397990325135636997326563412166878379337010329921386106117366705636577649 : Int) * (7675853069115571889329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P02AtanP5 * (q11EdgeS005G027082P02AtanDown ^ 2)) = N3.frac (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P02AtanP5 * (q11EdgeS005G027082P02AtanDown ^ 2)) = q11EdgeS005G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P02AtanDown ^ 2) 5 q11EdgeS005G027082P02AtanP5 q11EdgeS005G027082P02AtanP6 q11EdgeS005G027082P02AtanP5_exact hBridge19
def q11EdgeS005G027082P02AtanSeries : QI := ⟨((-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053 : Rat) / (4095 * 2 ^ 520)), ((-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G027082P02AtanShifted : QI := ⟨((755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Rat) / (390529632568359375 * 2 ^ 520)), ((755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G027082P02AtanPositive : QI := ⟨((755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Rat) / (390529632568359375 * 2 ^ 520)), ((755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G027082P02AtanValue : QI := ⟨((-9689214497 : Rat) / 17179869184), ((-310054863903 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_855b51e4bc40a1fe : q11EdgeS005G027082P02AtanSeries.lo = N3.frac (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_903b8a78ac7f9b79 : q11EdgeS005G027082P02AtanSeries.hi = N3.frac (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanSeries_exact : atser q11EdgeS005G027082P02AtanRatio = q11EdgeS005G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P02AtanRatio q11EdgeS005G027082P02AtanDown q11EdgeS005G027082P02AtanUp q11EdgeS005G027082P02AtanH0 q11EdgeS005G027082P02AtanP6 q11EdgeS005G027082P02AtanSeries
    q11EdgeS005G027082P02AtanDown_exact q11EdgeS005G027082P02AtanUp_exact q11EdgeS005G027082P02AtanH0_exact q11EdgeS005G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02AtanDown = N3.frac (-87611945927) (1099511627776) := by simp only [q11EdgeS005G027082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P02AtanUp = N3.frac (-43805972963) (549755813888) := by simp only [q11EdgeS005G027082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P02AtanH0 = N3.frac (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95a08dd63ea39577
  have hBridge7 : q11EdgeS005G027082P02AtanP6 = N3.frac (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c797c0f30887ddba
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-87611945927 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-87611945927 : Int) * (811693710445454114247451394048231852770300763730031411652059679279210277500727192789506595279602182928110690132506668097023 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-71114065468833120940407391832914458714870615663442314863671730359187133167656375517852756118646379896768796312159826670283315065675321 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) = N3.frac (-71114065468833120940407391832914458714870615663442314863671730359187133167656375517852756118646379896768796312159826670283315065675321) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082P02AtanDown) = N3.frac (87611945927) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-87611945927) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (87611945927 : Int) * (204531365289419987513063060733821301995927033597603203503711635128473188803726588006347913909618353113985418700522194653544543007521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) = N3.frac (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat)) = N3.frac (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-71114065468833120940407391832914458714870615663442314863671730359187133167656375517852756118646379896768796312159826670283315065675321 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) - (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat))) = N3.frac (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-71114065468833120940407391832914458714870615663442314863671730359187133167656375517852756118646379896768796312159826670283315065675321 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17919390916112148651187496083152668850547896441790724142169160720676546715541355644504360166198734318229282570656605124649713000860855806316967 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1117631188479481583383994469553079331229982183067325027192114985837748054447816676742298273709085263970459589283347407999373483380248592870225407607452473427843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) + (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat))) = N3.frac (-1117631188479481583383994469553079331229982183067325027192114985837748054447816676742298273709085263970459589283347407999373483380248592870225407607452473427843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-43805972963 : Int) * 1099511627776 - (-87611945927 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082P02AtanUp - q11EdgeS005G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1117631188479481583383994469553079331229982183067325027192114985837748054447816676742298273709085263970459589283347407999373483380248592870225407607452473427843 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) + (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P02AtanUp - q11EdgeS005G027082P02AtanDown)) = N3.frac (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082P02AtanSeries.lo = N3.frac (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_855b51e4bc40a1fe
  have hBridge53 : q11EdgeS005G027082P02AtanSeries.hi = N3.frac (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_903b8a78ac7f9b79
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) - (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat))) = q11EdgeS005G027082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082P02AtanDown * q11EdgeS005G027082P02AtanH0) + (((-q11EdgeS005G027082P02AtanDown) * q11EdgeS005G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P02AtanUp - q11EdgeS005G027082P02AtanDown)) = q11EdgeS005G027082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_92aadf336da312ee : q11EdgeS005G027082P02AtanShifted.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4600fcda8efd54ea : q11EdgeS005G027082P02AtanShifted.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanShifted_exact : atanS q11EdgeS005G027082P02AtanReduced = q11EdgeS005G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P02AtanReduced q11EdgeS005G027082P02AtanRatio q11EdgeS005G027082P02AtanIndex q11EdgeS005G027082P02AtanSeries q11EdgeS005G027082P02AtanShifted
    q11EdgeS005G027082P02AtanIndex_exact q11EdgeS005G027082P02AtanRatio_exact q11EdgeS005G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P02AtanSeries.lo = N3.frac (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_855b51e4bc40a1fe
  have hBridge9 : q11EdgeS005G027082P02AtanSeries.hi = N3.frac (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_903b8a78ac7f9b79
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1117631188479492872600271620206729579352514569248700872366873313993957621019070702966729064763141301717364294485967892447392997041477122189415949946610453117053 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P02AtanSeries.lo) = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1117631188466698023070450481365571690573979167045284517797901928974979806698150779471831333494692610478414589661447916716431323259491733409818722079123215157123 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P02AtanSeries.hi) = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P02AtanShifted.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92aadf336da312ee
  have hBridge21 : q11EdgeS005G027082P02AtanShifted.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4600fcda8efd54ea
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P02AtanSeries.lo) = q11EdgeS005G027082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P02AtanSeries.hi) = q11EdgeS005G027082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_67bfb2ab90951790 : q11EdgeS005G027082P02AtanPositive.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9206b9bc852f097e : q11EdgeS005G027082P02AtanPositive.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P02AtanPositive_exact : atanP q11EdgeS005G027082P02AtanMagnitude = q11EdgeS005G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P02AtanMagnitude q11EdgeS005G027082P02AtanReduced q11EdgeS005G027082P02AtanShifted q11EdgeS005G027082P02AtanPositive
    q11EdgeS005G027082P02AtanReduced_exact q11EdgeS005G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02AtanMagnitude = N3.frac (5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5715240516410134527139 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P02AtanShifted.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92aadf336da312ee
  have hBridge10 : q11EdgeS005G027082P02AtanShifted.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4600fcda8efd54ea
  have hBridge11 : q11EdgeS005G027082P02AtanPositive.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67bfb2ab90951790
  have hBridge12 : q11EdgeS005G027082P02AtanPositive.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9206b9bc852f097e
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082P02AtanShifted.lo = q11EdgeS005G027082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082P02AtanShifted.hi = q11EdgeS005G027082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082P02AtanValue_exact : atanI q11EdgeS005G027082P02AtanArgument = q11EdgeS005G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P02AtanArgument q11EdgeS005G027082P02AtanMagnitude q11EdgeS005G027082P02AtanPositive q11EdgeS005G027082P02AtanValue
    q11EdgeS005G027082P02AtanMagnitude_exact q11EdgeS005G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02AtanArgument = N3.frac (-5715240516410134527139) (9035711206075000000000) := by simp only [q11EdgeS005G027082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5715240516410134527139 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P02AtanPositive.lo = N3.frac (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67bfb2ab90951790
  have hBridge10 : q11EdgeS005G027082P02AtanPositive.hi = N3.frac (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9206b9bc852f097e
  have hBridge11 : (-q11EdgeS005G027082P02AtanPositive.hi) = N3.frac (-755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-620109727808 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (-755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1309452961067390728387341994533221749452657851844149847471659895091284828417161849272659391571478892569811131718147969089109145493398681598882289690856331649314082316389187584 rfl
  have hInt14 : (-755997667926447461530209491313168826124533097498939378706102190920202333905757208530694011161687536562281342853629395652400852825833901096106233468366039800444615179322396141 : Int) * 1099511627776 < ((-620109727808 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31000492866079367383059186317680103380057066010485183821747920144081961210552380952039711235978859783476965432087879989165321062141386856455742356993140350685917683610812415 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P02AtanPositive.hi)) = N3.frac (-620109727808) 1099511627776 := root129_rdn_cert (-620109727808 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P02AtanPositive.lo) = N3.frac (-755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-620109727806 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (-755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1310636722665937839859889387075206101822821331806601493899928031797018534235673956730425201537831437591743486577113015096287226675715921941153993328282017222565509995331321855 rfl
  have hInt19 : (-755997667925227249590981737478418144040453274568647677658077960554828604948899995755694380144340640199435860438547007353195293287988342372997156478437159319856060289364390419 : Int) * 1099511627776 ≤ (-620109727806 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29816731267532255910511793775695751009893586048033537393479783438348255392040273494273901269626314761544610573122833981987239879824146514184038719567454777434490004668678144 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P02AtanPositive.lo)) = N3.frac (-620109727806) 1099511627776 := root129_rup_cert (-620109727806 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P02AtanValue.lo = N3.frac (-9689214497) (17179869184) := by simp only [q11EdgeS005G027082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P02AtanValue.hi = N3.frac (-310054863903) (549755813888) := by simp only [q11EdgeS005G027082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-620109727808 : Int) * 17179869184 = (-9689214497 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P02AtanPositive.hi)) = q11EdgeS005G027082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-620109727806 : Int) * 549755813888 = (-310054863903 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P02AtanPositive.lo)) = q11EdgeS005G027082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P02 : EV := ⟨⟨((163533614911 : Rat) / 1099511627776), ((81766807457 : Rat) / 549755813888)⟩, ⟨((-546044240653 : Rat) / 2199023255552), ((-273022120325 : Rat) / 1099511627776)⟩, ⟨((-9689214497 : Rat) / 17179869184), ((-310054863903 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G027082P02AtU_exact : edge q11EdgeS005G027082P02U q11EdgeS005G027082Y = q11EdgeS005G027082P02 := by
  refine q11Edge082_exact q11EdgeS005G027082P02U q11EdgeS005G027082Y q11EdgeS005G027082P02LogArgument q11EdgeS005G027082P02AtanArgument q11EdgeS005G027082P02LogValue q11EdgeS005G027082P02AtanValue q11EdgeS005G027082P02
    q11EdgeS005G027082P02LogArgument_exact q11EdgeS005G027082P02AtanArgument_exact q11EdgeS005G027082P02LogValue_exact q11EdgeS005G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P02U = N3.frac (-5715240516410134527139) (13704999256244439445000) := by simp only [q11EdgeS005G027082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-5715240516410134527139 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P02LogValue.lo = N3.frac (-546044240653) (1099511627776) := by simp only [q11EdgeS005G027082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P02LogValue.hi = N3.frac (-273022120325) (549755813888) := by simp only [q11EdgeS005G027082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-546044240653 : Int) * (2199023255552 : Int) = (-546044240653 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) = N3.frac (-546044240653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-273022120325 : Int) * (1099511627776 : Int) = (-273022120325 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) = N3.frac (-273022120325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P02AtanValue.lo = N3.frac (-9689214497) (17179869184) := by simp only [q11EdgeS005G027082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P02AtanValue.hi = N3.frac (-310054863903) (549755813888) := by simp only [q11EdgeS005G027082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-273022120325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1372533748101 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1372533748101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5715240516410134527139 : Int) * (-1372533748101 : Int) * (15068806040902192946720612024320000 : Int) = (7844360487287096739875722974213039 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (7844360487287096739875722974213039) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (735781544965927389976592384 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-9689214497 : Int) * (735781544965927389976592384 : Int) = (-273590450026897638966484375 : Int) * 2740999851248887889 * 17179869184 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.lo) = N3.frac (-273590450026897638966484375) (735781544965927389976592384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (735781544965927389976592384 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7844360487287096739875722974213039 : Int) * 735781544965927389976592384 + (-273590450026897638966484375 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (2241228070736233093842122974213039 : Int) * 15068806040902192946720612024320000 * 735781544965927389976592384 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.lo)) = N3.frac (2241228070736233093842122974213039) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-546044240653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2745067496205 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2745067496205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5715240516410134527139 : Int) * (-2745067496205 : Int) * (6027522416360877178688244809728000 : Int) = (3137744194918267840260135270401499 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (3137744194918267840260135270401499) (6027522416360877178688244809728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-310054863903 : Int) * (23545009438909676479250956288 : Int) = (-8754894400832487849408515625 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.hi) = N3.frac (-8754894400832487849408515625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3137744194918267840260135270401499 : Int) * 23545009438909676479250956288 + (-8754894400832487849408515625 : Int) * 6027522416360877178688244809728000) * (6027522416360877178688244809728000 : Int) = (896491228305150950811555270401499 : Int) * 6027522416360877178688244809728000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.hi)) = N3.frac (896491228305150950811555270401499) (6027522416360877178688244809728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt79 : (163533614911 : Int) * 15068806040902192946720612024320000 ≤ (2241228070736233093842122974213039 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2241228070736233093842122974213039 : Int) * 1099511627776 < ((163533614911 : Int)+1) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.lo))) = N3.frac (163533614911) 1099511627776 := root129_rdn_cert (163533614911 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6027522416360877178688244809728000 : Nat) := by decide +kernel
  have hInt83 : ((163533614914 : Int)-1) * 6027522416360877178688244809728000 < (896491228305150950811555270401499 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (896491228305150950811555270401499 : Int) * 1099511627776 ≤ (163533614914 : Int) * 6027522416360877178688244809728000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.hi))) = N3.frac (163533614914) 1099511627776 := root129_rup_cert (163533614914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P02.g.lo = N3.frac (163533614911) (1099511627776) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (163533614911 : Int) * 1099511627776 = (163533614911 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.lo))) = q11EdgeS005G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P02.g.hi = N3.frac (81766807457) (549755813888) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (163533614914 : Int) * 549755813888 = (81766807457 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P02AtanValue.hi))) = q11EdgeS005G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P02.l.lo = N3.frac (-546044240653) (2199023255552) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-546044240653 : Int) * 2199023255552 = (-546044240653 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.lo) = q11EdgeS005G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P02.l.hi = N3.frac (-273022120325) (1099511627776) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-273022120325 : Int) * 1099511627776 = (-273022120325 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P02LogValue.hi) = q11EdgeS005G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P02.a.lo = N3.frac (-9689214497) (17179869184) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-9689214497 : Int) * 17179869184 = (-9689214497 : Int) * 17179869184 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P02AtanValue.lo = q11EdgeS005G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P02.a.hi = N3.frac (-310054863903) (549755813888) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-310054863903 : Int) * 549755813888 = (-310054863903 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P02AtanValue.hi = q11EdgeS005G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P02_exact : edge (q11EdgeS005G027082X - pinnedEdge 2) q11EdgeS005G027082Y = q11EdgeS005G027082P02 := by
  rw [q11EdgeS005G027082P02U_exact]
  exact q11EdgeS005G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
