/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082P02U : Rat := ((-13997217916737897689419 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082P02LogArgument : Rat := ((1144780704280727844079888253861657898984557561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082P02AtanArgument : Rat := ((-13997217916737897689419 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082P02U_exact : q11EdgeS005G025082X - pinnedEdge 2 = q11EdgeS005G025082P02U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (16 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-13997217916737897689419 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 2) = N3.frac (-13997217916737897689419) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P02U = N3.frac (-13997217916737897689419) (41187662129710700845000) := by simp only [q11EdgeS005G025082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-13997217916737897689419 : Int) * 41187662129710700845000 = (-13997217916737897689419 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 2) = q11EdgeS005G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P02LogArgument_exact : q11EdgeS005G025082P02U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P02LogArgument := by
  have hBridge1 : q11EdgeS005G025082P02U = N3.frac (-13997217916737897689419) (41187662129710700845000) := by simp only [q11EdgeS005G025082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13997217916737897689419 : Int) * (-13997217916737897689419 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (195922109408648412573565753861657898984557561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02U * q11EdgeS005G025082P02U) = N3.frac (195922109408648412573565753861657898984557561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02U ^ 2) = (q11EdgeS005G025082P02U * q11EdgeS005G025082P02U) := pow_two q11EdgeS005G025082P02U
  have hBridge8 : (q11EdgeS005G025082P02U ^ 2) = N3.frac (195922109408648412573565753861657898984557561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((195922109408648412573565753861657898984557561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P02U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P02LogArgument = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 = (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P02U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P02AtanArgument_exact : q11EdgeS005G025082P02U / q11EdgeS005G025082Y = q11EdgeS005G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P02U = N3.frac (-13997217916737897689419) (41187662129710700845000) := by simp only [q11EdgeS005G025082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13997217916737897689419 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-13997217916737897689419 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02U / q11EdgeS005G025082Y) = N3.frac (-13997217916737897689419) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P02AtanArgument = N3.frac (-13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-13997217916737897689419 : Int) * 30803548413650000000000 = (-13997217916737897689419 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P02U / q11EdgeS005G025082Y) = q11EdgeS005G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P02LogK : Int := 0
def q11EdgeS005G025082P02LogDown : Rat := ((741972559871 : Rat) / 1099511627776)
def q11EdgeS005G025082P02LogUp : Rat := ((362291289 : Rat) / 536870912)
def q11EdgeS005G025082P02LogY : Rat := ((-357539067905 : Rat) / 1841484187647)
theorem q11EdgeS005G025082P02LogK_exact : logRed q11EdgeS005G025082P02LogArgument = q11EdgeS005G025082P02LogK := by
  have hBridge1 : q11EdgeS005G025082P02LogArgument = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (817254388442769742753514461074932022808740041 : Int) * 1144780704280727844079888253861657898984557561 + (-551499697993633923258525487851404682874792890 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P02LogArgument.num = (1144780704280727844079888253861657898984557561 : Int) ∧ q11EdgeS005G025082P02LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (817254388442769742753514461074932022808740041) (-551499697993633923258525487851404682874792890) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1144780704280727844079888253861657898984557561 := by decide +kernel
  have hInt6 : (1144780704280727844079888253861657898984557561 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1144780704280727844079888253861657898984557561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1144780704280727844079888253861657898984557561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P02LogArgument / pow2z (-1 : Int)) = N3.frac (1144780704280727844079888253861657898984557561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (848211755855602512599407346850541857012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 848211755855602512599407346850541857012500000 < (1144780704280727844079888253861657898984557561 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G025082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (149 : Int) - 150 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1144780704280727844079888253861657898984557561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G025082P02LogArgument (-1) he hBridge43
theorem q11EdgeS005G025082P02LogDown_exact : rdn (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK) = q11EdgeS005G025082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogArgument = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1144780704280727844079888253861657898984557561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK) = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : (741972559871 : Int) * 1696423511711205025198814693701083714025000000 ≤ (1144780704280727844079888253861657898984557561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1144780704280727844079888253861657898984557561 : Int) * 1099511627776 < ((741972559871 : Int)+1) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK)) = N3.frac (741972559871) 1099511627776 := root129_rdn_cert (741972559871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P02LogDown = N3.frac (741972559871) (1099511627776) := by simp only [q11EdgeS005G025082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (741972559871 : Int) * 1099511627776 = (741972559871 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK)) = q11EdgeS005G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P02LogUp_exact : rup (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK) = q11EdgeS005G025082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogArgument = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1144780704280727844079888253861657898984557561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1144780704280727844079888253861657898984557561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK) = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : ((741972559872 : Int)-1) * 1696423511711205025198814693701083714025000000 < (1144780704280727844079888253861657898984557561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1144780704280727844079888253861657898984557561 : Int) * 1099511627776 ≤ (741972559872 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK)) = N3.frac (741972559872) 1099511627776 := root129_rup_cert (741972559872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P02LogUp = N3.frac (362291289) (536870912) := by simp only [q11EdgeS005G025082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (741972559872 : Int) * 536870912 = (362291289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P02LogArgument / pow2z q11EdgeS005G025082P02LogK)) = q11EdgeS005G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P02LogY_exact : logCoordinate q11EdgeS005G025082P02LogDown = q11EdgeS005G025082P02LogY := by
  have hBridge1 : q11EdgeS005G025082P02LogDown = N3.frac (741972559871) (1099511627776) := by simp only [q11EdgeS005G025082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((741972559871 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-357539067905 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P02LogDown - (1 : Rat)) = N3.frac (-357539067905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((741972559871 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1841484187647 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P02LogDown + (1 : Rat)) = N3.frac (1841484187647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-357539067905 : Int) * 1099511627776 * (1841484187647 : Int) = (-357539067905 : Int) * 1099511627776 * (1841484187647 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P02LogDown - (1 : Rat)) / (q11EdgeS005G025082P02LogDown + (1 : Rat))) = N3.frac (-357539067905) (1841484187647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P02LogDown = ((q11EdgeS005G025082P02LogDown - (1 : Rat)) / (q11EdgeS005G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P02LogDown = N3.frac (-357539067905) (1841484187647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-357539067905 : Int) * 1841484187647 = (-357539067905 : Int) * 1841484187647 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P02LogDown = q11EdgeS005G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P02LogH0 : Rat := ((34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748 : Rat) / 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773)
def q11EdgeS005G025082P02LogH1 : Rat := ((3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239 : Rat) / 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397)
def q11EdgeS005G025082P02LogH2 : Rat := ((3085902326853507962028677127867046100567402248730290576842620842420683072608 : Rat) / 15013041797024066457644413738060092256447121135021448168279690728606215393665)
def q11EdgeS005G025082P02LogH3 : Rat := ((130315638806046202647996301711245519144042032391991 : Rat) / 885447265985133618283766149530773981628315501813837)
def q11EdgeS005G025082P02LogH4 : Rat := ((4272467979177625821240436 : Rat) / 37301704146893246581362699)
def q11EdgeS005G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P02LogP1 : Rat := ((127834185078376201089025 : Rat) / 3391064013353931507396609)
def q11EdgeS005G025082P02LogP2 : Rat := ((16341578874652540585366075536397283595975450625 : Rat) / 11499315142664072964724235708191869891276824698881)
def q11EdgeS005G025082P02LogP3 : Rat := ((2089012418335215555901625578239036205139462200254558506382290116890625 : Rat) / 38994913758504068721154321397558681185576938013042722515012183710665494529)
def q11EdgeS005G025082P02LogP4 : Rat := ((267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625 : Rat) / 132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161)
def q11EdgeS005G025082P02LogP5 : Rat := ((34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625 : Rat) / 448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049)
def q11EdgeS005G025082P02LogP6 : Rat := ((4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625 : Rat) / 1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841)
theorem q11EdgeS005G025082P02LogH6_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 6 0 = q11EdgeS005G025082P02LogH6 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P02LogH5_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 5 1 = q11EdgeS005G025082P02LogH5 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3391064013353931507396609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH6)) = q11EdgeS005G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 5 0 q11EdgeS005G025082P02LogH6 q11EdgeS005G025082P02LogH5 q11EdgeS005G025082P02LogH6_exact hBridge32
theorem q11EdgeS005G025082P02LogH4_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 4 2 = q11EdgeS005G025082P02LogH4 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH4 = N3.frac (4272467979177625821240436) (37301704146893246581362699) := by simp only [q11EdgeS005G025082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (1 : Int) * (37301704146893246581362699 : Int) = (127834185078376201089025 : Int) * 3391064013353931507396609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH5) = N3.frac (127834185078376201089025) (37301704146893246581362699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37301704146893246581362699 + (127834185078376201089025 : Int) * 9) * (37301704146893246581362699 : Int) = (4272467979177625821240436 : Int) * 9 * 37301704146893246581362699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH5)) = N3.frac (4272467979177625821240436) (37301704146893246581362699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4272467979177625821240436 : Int) * 37301704146893246581362699 = (4272467979177625821240436 : Int) * 37301704146893246581362699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH5)) = q11EdgeS005G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 4 1 q11EdgeS005G025082P02LogH5 q11EdgeS005G025082P02LogH4 q11EdgeS005G025082P02LogH5_exact hBridge32
theorem q11EdgeS005G025082P02LogH3_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 3 3 = q11EdgeS005G025082P02LogH3 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH3 = N3.frac (130315638806046202647996301711245519144042032391991) (885447265985133618283766149530773981628315501813837) := by simp only [q11EdgeS005G025082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH4 = N3.frac (4272467979177625821240436) (37301704146893246581362699) := by simp only [q11EdgeS005G025082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37301704146893246581362699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (126492466569304802611966592790110568804045071687691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (4272467979177625821240436 : Int) * (126492466569304802611966592790110568804045071687691 : Int) = (546167462391628576575672703019278619999565814900 : Int) * 3391064013353931507396609 * 37301704146893246581362699 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH4) = N3.frac (546167462391628576575672703019278619999565814900) (126492466569304802611966592790110568804045071687691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (126492466569304802611966592790110568804045071687691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (885447265985133618283766149530773981628315501813837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 126492466569304802611966592790110568804045071687691 + (546167462391628576575672703019278619999565814900 : Int) * 7) * (885447265985133618283766149530773981628315501813837 : Int) = (130315638806046202647996301711245519144042032391991 : Int) * 7 * 126492466569304802611966592790110568804045071687691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH4)) = N3.frac (130315638806046202647996301711245519144042032391991) (885447265985133618283766149530773981628315501813837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (885447265985133618283766149530773981628315501813837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (885447265985133618283766149530773981628315501813837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130315638806046202647996301711245519144042032391991 : Int) * 885447265985133618283766149530773981628315501813837 = (130315638806046202647996301711245519144042032391991 : Int) * 885447265985133618283766149530773981628315501813837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH4)) = q11EdgeS005G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 3 2 q11EdgeS005G025082P02LogH4 q11EdgeS005G025082P02LogH3 q11EdgeS005G025082P02LogH4_exact hBridge32
theorem q11EdgeS005G025082P02LogH2_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 2 4 = q11EdgeS005G025082P02LogH2 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH2 = N3.frac (3085902326853507962028677127867046100567402248730290576842620842420683072608) (15013041797024066457644413738060092256447121135021448168279690728606215393665) := by simp only [q11EdgeS005G025082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH3 = N3.frac (130315638806046202647996301711245519144042032391991) (885447265985133618283766149530773981628315501813837) := by simp only [q11EdgeS005G025082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (885447265985133618283766149530773981628315501813837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3002608359404813291528882747612018451289424227004289633655938145721243078733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (130315638806046202647996301711245519144042032391991 : Int) * (3002608359404813291528882747612018451289424227004289633655938145721243078733 : Int) = (16658793489738934099958876051005529855595604345200188637336539339887998775 : Int) * 3391064013353931507396609 * 885447265985133618283766149530773981628315501813837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH3) = N3.frac (16658793489738934099958876051005529855595604345200188637336539339887998775) (3002608359404813291528882747612018451289424227004289633655938145721243078733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3002608359404813291528882747612018451289424227004289633655938145721243078733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15013041797024066457644413738060092256447121135021448168279690728606215393665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3002608359404813291528882747612018451289424227004289633655938145721243078733 + (16658793489738934099958876051005529855595604345200188637336539339887998775 : Int) * 5) * (15013041797024066457644413738060092256447121135021448168279690728606215393665 : Int) = (3085902326853507962028677127867046100567402248730290576842620842420683072608 : Int) * 5 * 3002608359404813291528882747612018451289424227004289633655938145721243078733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH3)) = N3.frac (3085902326853507962028677127867046100567402248730290576842620842420683072608) (15013041797024066457644413738060092256447121135021448168279690728606215393665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15013041797024066457644413738060092256447121135021448168279690728606215393665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15013041797024066457644413738060092256447121135021448168279690728606215393665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3085902326853507962028677127867046100567402248730290576842620842420683072608 : Int) * 15013041797024066457644413738060092256447121135021448168279690728606215393665 = (3085902326853507962028677127867046100567402248730290576842620842420683072608 : Int) * 15013041797024066457644413738060092256447121135021448168279690728606215393665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH3)) = q11EdgeS005G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 2 3 q11EdgeS005G025082P02LogH3 q11EdgeS005G025082P02LogH2 q11EdgeS005G025082P02LogH3_exact hBridge32
theorem q11EdgeS005G025082P02LogH1_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 1 5 = q11EdgeS005G025082P02LogH1 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH1 = N3.frac (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239) (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397) := by simp only [q11EdgeS005G025082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH2 = N3.frac (3085902326853507962028677127867046100567402248730290576842620842420683072608) (15013041797024066457644413738060092256447121135021448168279690728606215393665) := by simp only [q11EdgeS005G025082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15013041797024066457644413738060092256447121135021448168279690728606215393665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (3085902326853507962028677127867046100567402248730290576842620842420683072608 : Int) * (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) = (78896761836956621205501515900843627856175038359260938500241308577419752569181321606504702549385440 : Int) * 3391064013353931507396609 * 15013041797024066457644413738060092256447121135021448168279690728606215393665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH2) = N3.frac (78896761836956621205501515900843627856175038359260938500241308577419752569181321606504702549385440) (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 + (78896761836956621205501515900843627856175038359260938500241308577419752569181321606504702549385440 : Int) * 3) * (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) = (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239 : Int) * 3 * 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH2)) = N3.frac (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239) (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239 : Int) * 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 = (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239 : Int) * 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH2)) = q11EdgeS005G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 1 4 q11EdgeS005G025082P02LogH2 q11EdgeS005G025082P02LogH1 q11EdgeS005G025082P02LogH2_exact hBridge32
theorem q11EdgeS005G025082P02LogH0_exact : hsum (q11EdgeS005G025082P02LogY ^ 2) 0 6 = q11EdgeS005G025082P02LogH0 := by
  have hBridge1 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge8 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P02LogH0 = N3.frac (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748) (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773) := by simp only [q11EdgeS005G025082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P02LogH1 = N3.frac (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239) (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397) := by simp only [q11EdgeS005G025082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127834185078376201089025 : Int) * (3472909146428073339423327091121946579885562019395566408197904991397928335450966345718053648164124239 : Int) * (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) = (443956510584871842089770233536137913877888908959891084509781473377243528325306684329396561919093509316154623372647199376975 : Int) * 3391064013353931507396609 * 10182037153773350154653476725663308856088160943108916409092991048461525748645355072334646836844216397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH1) = N3.frac (443956510584871842089770233536137913877888908959891084509781473377243528325306684329396561919093509316154623372647199376975) (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 + (443956510584871842089770233536137913877888908959891084509781473377243528325306684329396561919093509316154623372647199376975 : Int) * 1) * (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) = (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748 : Int) * 1 * 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH1)) = N3.frac (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748) (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748 : Int) * 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 = (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748 : Int) * 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P02LogY ^ 2) * q11EdgeS005G025082P02LogH1)) = q11EdgeS005G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 0 5 q11EdgeS005G025082P02LogH1 q11EdgeS005G025082P02LogH0 q11EdgeS005G025082P02LogH1_exact hBridge32
theorem q11EdgeS005G025082P02LogP0_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P02LogP0 := by
  have hBridge1 : q11EdgeS005G025082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P02LogP1_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P02LogP1 := by
  have hBridge1 : q11EdgeS005G025082P02LogP1 = N3.frac (127834185078376201089025) (3391064013353931507396609) := by simp only [q11EdgeS005G025082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (127834185078376201089025 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP0 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127834185078376201089025 : Int) * 3391064013353931507396609 = (127834185078376201089025 : Int) * 3391064013353931507396609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP0 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 0 q11EdgeS005G025082P02LogP0 q11EdgeS005G025082P02LogP1 q11EdgeS005G025082P02LogP0_exact hBridge19
theorem q11EdgeS005G025082P02LogP2_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P02LogP2 := by
  have hBridge1 : q11EdgeS005G025082P02LogP2 = N3.frac (16341578874652540585366075536397283595975450625) (11499315142664072964724235708191869891276824698881) := by simp only [q11EdgeS005G025082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP1 = N3.frac (127834185078376201089025) (3391064013353931507396609) := by simp only [q11EdgeS005G025082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11499315142664072964724235708191869891276824698881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127834185078376201089025 : Int) * (127834185078376201089025 : Int) * (11499315142664072964724235708191869891276824698881 : Int) = (16341578874652540585366075536397283595975450625 : Int) * 3391064013353931507396609 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP1 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (16341578874652540585366075536397283595975450625) (11499315142664072964724235708191869891276824698881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11499315142664072964724235708191869891276824698881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11499315142664072964724235708191869891276824698881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16341578874652540585366075536397283595975450625 : Int) * 11499315142664072964724235708191869891276824698881 = (16341578874652540585366075536397283595975450625 : Int) * 11499315142664072964724235708191869891276824698881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP1 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 1 q11EdgeS005G025082P02LogP1 q11EdgeS005G025082P02LogP2 q11EdgeS005G025082P02LogP1_exact hBridge19
theorem q11EdgeS005G025082P02LogP3_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P02LogP3 := by
  have hBridge1 : q11EdgeS005G025082P02LogP3 = N3.frac (2089012418335215555901625578239036205139462200254558506382290116890625) (38994913758504068721154321397558681185576938013042722515012183710665494529) := by simp only [q11EdgeS005G025082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP2 = N3.frac (16341578874652540585366075536397283595975450625) (11499315142664072964724235708191869891276824698881) := by simp only [q11EdgeS005G025082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (11499315142664072964724235708191869891276824698881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38994913758504068721154321397558681185576938013042722515012183710665494529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16341578874652540585366075536397283595975450625 : Int) * (127834185078376201089025 : Int) * (38994913758504068721154321397558681185576938013042722515012183710665494529 : Int) = (2089012418335215555901625578239036205139462200254558506382290116890625 : Int) * 11499315142664072964724235708191869891276824698881 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP2 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (2089012418335215555901625578239036205139462200254558506382290116890625) (38994913758504068721154321397558681185576938013042722515012183710665494529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38994913758504068721154321397558681185576938013042722515012183710665494529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38994913758504068721154321397558681185576938013042722515012183710665494529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2089012418335215555901625578239036205139462200254558506382290116890625 : Int) * 38994913758504068721154321397558681185576938013042722515012183710665494529 = (2089012418335215555901625578239036205139462200254558506382290116890625 : Int) * 38994913758504068721154321397558681185576938013042722515012183710665494529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP2 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 2 q11EdgeS005G025082P02LogP2 q11EdgeS005G025082P02LogP3 q11EdgeS005G025082P02LogP2_exact hBridge19
theorem q11EdgeS005G025082P02LogP4_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P02LogP4 := by
  have hBridge1 : q11EdgeS005G025082P02LogP4 = N3.frac (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625) (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161) := by simp only [q11EdgeS005G025082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP3 = N3.frac (2089012418335215555901625578239036205139462200254558506382290116890625) (38994913758504068721154321397558681185576938013042722515012183710665494529) := by simp only [q11EdgeS005G025082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (38994913758504068721154321397558681185576938013042722515012183710665494529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2089012418335215555901625578239036205139462200254558506382290116890625 : Int) * (127834185078376201089025 : Int) * (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 : Int) = (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625 : Int) * 38994913758504068721154321397558681185576938013042722515012183710665494529 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP3 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625) (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625 : Int) * 132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 = (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625 : Int) * 132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP3 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 3 q11EdgeS005G025082P02LogP3 q11EdgeS005G025082P02LogP4 q11EdgeS005G025082P02LogP3_exact hBridge19
theorem q11EdgeS005G025082P02LogP5_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P02LogP5 := by
  have hBridge1 : q11EdgeS005G025082P02LogP5 = N3.frac (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625) (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049) := by simp only [q11EdgeS005G025082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP4 = N3.frac (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625) (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161) := by simp only [q11EdgeS005G025082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267047200116490194764917516299306035880442106470866199799791506566408005088041497671812890625 : Int) * (127834185078376201089025 : Int) * (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 : Int) = (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625 : Int) * 132234248750303248761733463969653361767378713546869044273934948681318516216173442497852556322652161 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP4 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625) (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625 : Int) * 448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 = (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625 : Int) * 448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP4 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 4 q11EdgeS005G025082P02LogP4 q11EdgeS005G025082P02LogP5 q11EdgeS005G025082P02LogP4_exact hBridge19
theorem q11EdgeS005G025082P02LogP6_exact : (q11EdgeS005G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P02LogP6 := by
  have hBridge1 : q11EdgeS005G025082P02LogP6 = N3.frac (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625) (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841) := by simp only [q11EdgeS005G025082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P02LogP5 = N3.frac (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625) (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049) := by simp only [q11EdgeS005G025082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge10 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge9.trans hBridge8
  have hInt11 : (448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34137761204353574164855633198140865757199042037610869245333878860022398021823690627919434116370949105249158212890625 : Int) * (127834185078376201089025 : Int) * (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 : Int) = (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625 : Int) * 448414802270045436702554149869168869197079996860507986543607498548854727718410480673735893200424492262491555090107377922049 * 3391064013353931507396609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P02LogP5 * (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625) (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625 : Int) * 1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 = (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625 : Int) * 1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P02LogP5 * (q11EdgeS005G025082P02LogY ^ 2)) = q11EdgeS005G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02LogY ^ 2) 5 q11EdgeS005G025082P02LogP5 q11EdgeS005G025082P02LogP6 q11EdgeS005G025082P02LogP5_exact hBridge19
def q11EdgeS005G025082P02LogPositive : QI := ⟨((-216223978313 : Rat) / 549755813888), ((-432447954077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P02LogPositive_exact : logPos q11EdgeS005G025082P02LogArgument q11EdgeS005G025082P02LogK = q11EdgeS005G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P02LogArgument q11EdgeS005G025082P02LogK q11EdgeS005G025082P02LogDown q11EdgeS005G025082P02LogUp q11EdgeS005G025082P02LogY q11EdgeS005G025082P02LogH0 q11EdgeS005G025082P02LogP6 q11EdgeS005G025082P02LogPositive
    q11EdgeS005G025082P02LogDown_exact q11EdgeS005G025082P02LogUp_exact q11EdgeS005G025082P02LogY_exact q11EdgeS005G025082P02LogH0_exact q11EdgeS005G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02LogDown = N3.frac (741972559871) (1099511627776) := by simp only [q11EdgeS005G025082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P02LogUp = N3.frac (362291289) (536870912) := by simp only [q11EdgeS005G025082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P02LogY = N3.frac (-357539067905) (1841484187647) := by simp only [q11EdgeS005G025082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P02LogH0 = N3.frac (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748) (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773) := by simp only [q11EdgeS005G025082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P02LogP6 = N3.frac (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625) (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841) := by simp only [q11EdgeS005G025082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (741972559871 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1841484187647 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-357539067905 : Int) * 1 < (0 : Int) * 1841484187647 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082P02LogY) = N3.frac (357539067905) (1841484187647) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-357539067905) (1841484187647))
  have hInt18 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-357539067905 : Int) * (34971896285378370468186439773462140842053048667219006048367558861639057562642913696207060338351779413528004365310915299374748 : Int) * (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) = (-12503819200744514457443158132364073191473478847041085951033894342230651501489988511295230687254389135510970228388035771660851429214262940 : Int) * 1841484187647 * 34527939774793498626096669539926002928175159758259114963857777388261814034317607011877663776432685904211849741938268099997773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0) = N3.frac (-12503819200744514457443158132364073191473478847041085951033894342230651501489988511295230687254389135510970228388035771660851429214262940) (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12503819200744514457443158132364073191473478847041085951033894342230651501489988511295230687254389135510970228388035771660851429214262940 : Int) * (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) = (-25007638401489028914886316264728146382946957694082171902067788684461303002979977022590461374508778271021940456776071543321702858428525880 : Int) * 1 * 63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) = N3.frac (-25007638401489028914886316264728146382946957694082171902067788684461303002979977022590461374508778271021940456776071543321702858428525880) (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2800166930853445121768621250361394567654906634965880998403086257359184876163352469282130761288987117078795494259097566440757017362930010492845978734241717168127 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (357539067905 : Int) * (4363972883958745642082907507573990272811981488023464706900705222115006369074058602486169053035959274807479881924631464284747725918212890625 : Int) * (2800166930853445121768621250361394567654906634965880998403086257359184876163352469282130761288987117078795494259097566440757017362930010492845978734241717168127 : Int) = (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 1841484187647 * 1520603299033169915183290311489275762171584271573691213398895204463734924743785471872152199473491674365079074634970734696800821355138728148128931841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) = N3.frac (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625) (2800166930853445121768621250361394567654906634965880998403086257359184876163352469282130761288987117078795494259097566440757017362930010492845978734241717168127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1841484187647 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-357539067905 : Int) * (-357539067905 : Int) * (3391064013353931507396609 : Int) = (127834185078376201089025 : Int) * 1841484187647 * 1841484187647 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) = N3.frac (127834185078376201089025) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082P02LogY ^ 2) = (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogY) := pow_two q11EdgeS005G025082P02LogY
  have hBridge39 : (q11EdgeS005G025082P02LogY ^ 2) = N3.frac (127834185078376201089025) (3391064013353931507396609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3391064013353931507396609 - (127834185078376201089025 : Int) * 1) * (3391064013353931507396609 : Int) = (3263229828275555306307584 : Int) * 1 * 3391064013353931507396609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2)) = N3.frac (3263229828275555306307584) (3391064013353931507396609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2800166930853445121768621250361394567654906634965880998403086257359184876163352469282130761288987117078795494259097566440757017362930010492845978734241717168127 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3391064013353931507396609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2694608010031118748871242458501581497232929801877200485729883457115100418869797693298322725540823189516582850597794349849633931861300056261218259983532191383552 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3263229828275555306307584 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 3391064013353931507396609 * (2694608010031118748871242458501581497232929801877200485729883457115100418869797693298322725540823189516582850597794349849633931861300056261218259983532191383552 : Int) = (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 2800166930853445121768621250361394567654906634965880998403086257359184876163352469282130761288987117078795494259097566440757017362930010492845978734241717168127 * (3263229828275555306307584 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))) = N3.frac (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625) (2694608010031118748871242458501581497232929801877200485729883457115100418869797693298322725540823189516582850597794349849633931861300056261218259983532191383552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2694608010031118748871242458501581497232929801877200485729883457115100418869797693298322725540823189516582850597794349849633931861300056261218259983532191383552 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * (1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 : Int) = (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 1 * 2694608010031118748871242458501581497232929801877200485729883457115100418869797693298322725540823189516582850597794349849633931861300056261218259983532191383552 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2)))) = N3.frac (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625) (1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G025082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G025082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((362291289 : Int) * 1099511627776 - (741972559871 : Int) * 536870912) * (1099511627776 : Int) = (1 : Int) * 536870912 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (741972559871 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (741972559871 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (741972559871 : Int) = (1 : Int) * 1099511627776 * (741972559871 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) / q11EdgeS005G025082P02LogDown) = N3.frac (1) (741972559871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-25007638401489028914886316264728146382946957694082171902067788684461303002979977022590461374508778271021940456776071543321702858428525880 : Int) * 1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 - (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131) * (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Int) = (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085 : Int) * 63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 * 1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) = N3.frac (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085) (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085 : Int) * 1 + (0 : Int) * 103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752) * (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Int) = (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085 : Int) * 103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogK : Rat) * L2.lo)) = N3.frac (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085) (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-25007638401489028914886316264728146382946957694082171902067788684461303002979977022590461374508778271021940456776071543321702858428525880 : Int) * 1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 + (1560290797293304643343303492990331209962732524544024492073942166502165369911877330648251798876733389562206105305372191201003999432866247177418212890625 : Int) * 63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131) * (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) = (-13600945221030573907732365842933606995128025106709686323380925906123895455958742908218154394824937304011755602664398491799463370579521037033492725779465699852945 : Int) * 63582655127310145944654636102222844734682377355562231218152820959066271930335942328256530759488342825895865777824418219346493175414110131 * 1347304005015559374435621229250790748616464900938600242864941728557550209434898846649161362770411594758291425298897174924816965930650028130609129991766095691776 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) = N3.frac (-13600945221030573907732365842933606995128025106709686323380925906123895455958742908218154394824937304011755602664398491799463370579521037033492725779465699852945) (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (741972559871 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-13600945221030573907732365842933606995128025106709686323380925906123895455958742908218154394824937304011755602664398491799463370579521037033492725779465699852945 : Int) * 741972559871 + (1 : Int) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584) * (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) = (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841 : Int) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 * 741972559871 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) / q11EdgeS005G025082P02LogDown)) = N3.frac (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841) (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841 : Int) * 1 + (0 : Int) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584) * (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Int) = (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841 : Int) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) / q11EdgeS005G025082P02LogDown)) + ((q11EdgeS005G025082P02LogK : Rat) * L2.hi)) = N3.frac (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841) (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 : Nat) := by decide +kernel
  have hInt114 : (-432447956626 : Int) * 103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 ≤ (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-40802835903376504506366012603669558905895081654389867749922549497758780009209695691083572104305588939052208800572935692425707556693179023761880242660801884715085 : Int) * 1099511627776 < ((-432447956626 : Int)+1) * 103742408386198071831542834652310887643467797372272218700600513098931366126487211191985424933321692796388439748015082469210906376660052166056903009365989368266752 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogK : Rat) * L2.lo))) = N3.frac (-432447956626) 1099511627776 := root129_rdn_cert (-432447956626 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 : Nat) := by decide +kernel
  have hInt118 : ((-432447954077 : Int)-1) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 < (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-13600945220983967328640799968880268765696758456078937035668555432007670328270323410808032041742363839041443841746133495034900344952671800949321496890789471453841 : Int) * 1099511627776 ≤ (-432447954077 : Int) * 34580802795399357277180944884103629214489265790757406233533504366310455375495737063995141644440564265462813249338360823070302125553350722018967669788663122755584 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) / q11EdgeS005G025082P02LogDown)) + ((q11EdgeS005G025082P02LogK : Rat) * L2.hi))) = N3.frac (-432447954077) 1099511627776 := root129_rup_cert (-432447954077 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082P02LogPositive.lo = N3.frac (-216223978313) (549755813888) := by simp only [q11EdgeS005G025082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082P02LogPositive.hi = N3.frac (-432447954077) (1099511627776) := by simp only [q11EdgeS005G025082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-432447956626 : Int) * 549755813888 = (-216223978313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogK : Rat) * L2.lo))) = q11EdgeS005G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-432447954077 : Int) * 1099511627776 = (-432447954077 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082P02LogY * q11EdgeS005G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P02LogY) * q11EdgeS005G025082P02LogP6) / ((1 : Rat) - (q11EdgeS005G025082P02LogY ^ 2))))) + ((q11EdgeS005G025082P02LogUp - q11EdgeS005G025082P02LogDown) / q11EdgeS005G025082P02LogDown)) + ((q11EdgeS005G025082P02LogK : Rat) * L2.hi))) = q11EdgeS005G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082P02LogValue : QI := ⟨((-216223978313 : Rat) / 549755813888), ((-432447954077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P02LogValue_exact : logI q11EdgeS005G025082P02LogArgument = q11EdgeS005G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P02LogArgument q11EdgeS005G025082P02LogK q11EdgeS005G025082P02LogPositive q11EdgeS005G025082P02LogValue q11EdgeS005G025082P02LogK_exact q11EdgeS005G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02LogArgument = N3.frac (1144780704280727844079888253861657898984557561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (1144780704280727844079888253861657898984557561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P02LogPositive.lo = N3.frac (-216223978313) (549755813888) := by simp only [q11EdgeS005G025082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P02LogPositive.hi = N3.frac (-432447954077) (1099511627776) := by simp only [q11EdgeS005G025082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P02LogValue.lo = N3.frac (-216223978313) (549755813888) := by simp only [q11EdgeS005G025082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P02LogValue.hi = N3.frac (-432447954077) (1099511627776) := by simp only [q11EdgeS005G025082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-216223978313 : Int) * 549755813888 = (-216223978313 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P02LogPositive.lo = q11EdgeS005G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-432447954077 : Int) * 1099511627776 = (-432447954077 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P02LogPositive.hi = q11EdgeS005G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P02AtanMagnitude : Rat := ((13997217916737897689419 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P02AtanReduced : Rat := ((13997217916737897689419 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P02AtanRatio : Rat := ((-2809112580174204621162 : Rat) / 75604314744037897689419)
def q11EdgeS005G025082P02AtanDown : Rat := ((-20426426429 : Rat) / 549755813888)
def q11EdgeS005G025082P02AtanUp : Rat := ((-40852852857 : Rat) / 1099511627776)
def q11EdgeS005G025082P02AtanIndex : Nat := 2
theorem q11EdgeS005G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P02AtanArgument = q11EdgeS005G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P02AtanArgument = N3.frac (-13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-13997217916737897689419 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P02AtanArgument) = N3.frac (13997217916737897689419) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-13997217916737897689419) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082P02AtanMagnitude = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13997217916737897689419 : Int) * 30803548413650000000000 = (13997217916737897689419 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P02AtanArgument) = q11EdgeS005G025082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P02AtanMagnitude = q11EdgeS005G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P02AtanMagnitude = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (13997217916737897689419 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P02AtanReduced = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13997217916737897689419 : Int) * 30803548413650000000000 = (13997217916737897689419 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P02AtanMagnitude = q11EdgeS005G025082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P02AtanIndex_exact : atIdx q11EdgeS005G025082P02AtanReduced = q11EdgeS005G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P02AtanReduced = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30803548413650000000000 ≤ (13997217916737897689419 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 30803548413650000000000 ≤ (13997217916737897689419 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (13997217916737897689419 : Int) * 8 < (5 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G025082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G025082P02AtanIndex]
theorem q11EdgeS005G025082P02AtanRatio_exact : (q11EdgeS005G025082P02AtanReduced - (q11EdgeS005G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P02AtanReduced * ((q11EdgeS005G025082P02AtanIndex : Rat) / 4)) = q11EdgeS005G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P02AtanReduced = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G025082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((13997217916737897689419 : Int) * 2 - (1 : Int) * 30803548413650000000000) * (30803548413650000000000 : Int) = (-1404556290087102310581 : Int) * 30803548413650000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P02AtanReduced - ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1404556290087102310581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13997217916737897689419 : Int) * (1 : Int) * (61607096827300000000000 : Int) = (13997217916737897689419 : Int) * 30803548413650000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P02AtanReduced * ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13997217916737897689419) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 61607096827300000000000 + (13997217916737897689419 : Int) * 1) * (61607096827300000000000 : Int) = (75604314744037897689419 : Int) * 1 * 61607096827300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P02AtanReduced * ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (75604314744037897689419) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75604314744037897689419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75604314744037897689419 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1404556290087102310581 : Int) * 61607096827300000000000 * (75604314744037897689419 : Int) = (-2809112580174204621162 : Int) * 30803548413650000000000 * (75604314744037897689419 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P02AtanReduced - ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P02AtanReduced * ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2809112580174204621162) (75604314744037897689419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P02AtanRatio = N3.frac (-2809112580174204621162) (75604314744037897689419) := by simp only [q11EdgeS005G025082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (75604314744037897689419 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (75604314744037897689419 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2809112580174204621162 : Int) * 75604314744037897689419 = (-2809112580174204621162 : Int) * 75604314744037897689419 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P02AtanReduced - ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P02AtanReduced * ((q11EdgeS005G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P02AtanDown_exact : rdn q11EdgeS005G025082P02AtanRatio = q11EdgeS005G025082P02AtanDown := by
  have hBridge1 : q11EdgeS005G025082P02AtanRatio = N3.frac (-2809112580174204621162) (75604314744037897689419) := by simp only [q11EdgeS005G025082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (75604314744037897689419 : Nat) := by decide +kernel
  have hInt3 : (-40852852858 : Int) * 75604314744037897689419 ≤ (-2809112580174204621162 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2809112580174204621162 : Int) * 1099511627776 < ((-40852852858 : Int)+1) * 75604314744037897689419 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P02AtanRatio) = N3.frac (-40852852858) 1099511627776 := root129_rdn_cert (-40852852858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-40852852858 : Int) * 549755813888 = (-20426426429 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P02AtanRatio) = q11EdgeS005G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P02AtanUp_exact : rup q11EdgeS005G025082P02AtanRatio = q11EdgeS005G025082P02AtanUp := by
  have hBridge1 : q11EdgeS005G025082P02AtanRatio = N3.frac (-2809112580174204621162) (75604314744037897689419) := by simp only [q11EdgeS005G025082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (75604314744037897689419 : Nat) := by decide +kernel
  have hInt3 : ((-40852852857 : Int)-1) * 75604314744037897689419 < (-2809112580174204621162 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2809112580174204621162 : Int) * 1099511627776 ≤ (-40852852857 : Int) * 75604314744037897689419 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P02AtanRatio) = N3.frac (-40852852857) 1099511627776 := root129_rup_cert (-40852852857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P02AtanUp = N3.frac (-40852852857) (1099511627776) := by simp only [q11EdgeS005G025082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-40852852857 : Int) * 1099511627776 = (-40852852857 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P02AtanRatio) = q11EdgeS005G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P02AtanH0 : Rat := ((8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G025082P02AtanH1 : Rat := ((9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G025082P02AtanH2 : Rat := ((19112795564141049995953255275814465521921432218293115897676879587176865917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G025082P02AtanH3 : Rat := ((9033342439201624691742804048360647205202004242159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G025082P02AtanH4 : Rat := ((3320790853870296083213615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P02AtanP1 : Rat := ((417238896659349692041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G025082P02AtanP2 : Rat := ((174088296885511491604995669866561538745681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G025082P02AtanP3 : Rat := ((72636408913816118091985842804425055485965019343715856768824921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G025082P02AtanP4 : Rat := ((30306735112497990107994604273400808028932284292326021717896295344460392990796153761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G025082P02AtanP5 : Rat := ((12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G025082P02AtanP6 : Rat := ((5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G025082P02AtanH6_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 6 0 = q11EdgeS005G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P02AtanH5_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 5 1 = q11EdgeS005G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-417238896659349692041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH6)) = q11EdgeS005G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 5 0 q11EdgeS005G025082P02AtanH6 q11EdgeS005G025082P02AtanH5 q11EdgeS005G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4af9d7d0c0d55878 : q11EdgeS005G025082P02AtanH4 = N3.frac (3320790853870296083213615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanH4_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 4 2 = q11EdgeS005G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH4 = N3.frac (3320790853870296083213615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4af9d7d0c0d55878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-417238896659349692041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-417238896659349692041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH5) = N3.frac (-417238896659349692041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-417238896659349692041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320790853870296083213615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH5)) = N3.frac (3320790853870296083213615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320790853870296083213615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320790853870296083213615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH5)) = q11EdgeS005G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 4 1 q11EdgeS005G025082P02AtanH5 q11EdgeS005G025082P02AtanH4 q11EdgeS005G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_955dd2f00a40dd9e : q11EdgeS005G025082P02AtanH3 = N3.frac (9033342439201624691742804048360647205202004242159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanH3_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 3 3 = q11EdgeS005G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH3 = N3.frac (9033342439201624691742804048360647205202004242159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_955dd2f00a40dd9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH4 = N3.frac (3320790853870296083213615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4af9d7d0c0d55878
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-417238896659349692041 : Int) * (3320790853870296083213615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1385563111905302091785122010193425559868338215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH4) = N3.frac (-1385563111905302091785122010193425559868338215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1385563111905302091785122010193425559868338215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033342439201624691742804048360647205202004242159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH4)) = N3.frac (9033342439201624691742804048360647205202004242159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033342439201624691742804048360647205202004242159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033342439201624691742804048360647205202004242159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH4)) = q11EdgeS005G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 3 2 q11EdgeS005G025082P02AtanH4 q11EdgeS005G025082P02AtanH3 q11EdgeS005G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb2bfea8652e8bbe : q11EdgeS005G025082P02AtanH2 = N3.frac (19112795564141049995953255275814465521921432218293115897676879587176865917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanH2_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 2 4 = q11EdgeS005G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH2 = N3.frac (19112795564141049995953255275814465521921432218293115897676879587176865917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb2bfea8652e8bbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH3 = N3.frac (9033342439201624691742804048360647205202004242159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_955dd2f00a40dd9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-417238896659349692041 : Int) * (9033342439201624691742804048360647205202004242159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3769061832478564563177594883489806454608370512639126646727512238956519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH3) = N3.frac (-3769061832478564563177594883489806454608370512639126646727512238956519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3769061832478564563177594883489806454608370512639126646727512238956519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112795564141049995953255275814465521921432218293115897676879587176865917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH3)) = N3.frac (19112795564141049995953255275814465521921432218293115897676879587176865917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112795564141049995953255275814465521921432218293115897676879587176865917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112795564141049995953255275814465521921432218293115897676879587176865917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH3)) = q11EdgeS005G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 2 3 q11EdgeS005G025082P02AtanH3 q11EdgeS005G025082P02AtanH2 q11EdgeS005G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b21f06f6a2d1828e : q11EdgeS005G025082P02AtanH1 = N3.frac (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanH1_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 1 5 = q11EdgeS005G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH1 = N3.frac (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b21f06f6a2d1828e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH2 = N3.frac (19112795564141049995953255275814465521921432218293115897676879587176865917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb2bfea8652e8bbe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-417238896659349692041 : Int) * (19112795564141049995953255275814465521921432218293115897676879587176865917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7974601733257924757851332876405166257536288534831359349275971657482183115080013386973499066597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH2) = N3.frac (-7974601733257924757851332876405166257536288534831359349275971657482183115080013386973499066597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7974601733257924757851332876405166257536288534831359349275971657482183115080013386973499066597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH2)) = N3.frac (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH2)) = q11EdgeS005G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 1 4 q11EdgeS005G025082P02AtanH2 q11EdgeS005G025082P02AtanH1 q11EdgeS005G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7c186be6365cefd : q11EdgeS005G025082P02AtanH0 = N3.frac (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanH0_exact : hsum (-q11EdgeS005G025082P02AtanDown ^ 2) 0 6 = q11EdgeS005G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge8 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (-417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P02AtanH0 = N3.frac (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7c186be6365cefd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P02AtanH1 = N3.frac (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b21f06f6a2d1828e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-417238896659349692041 : Int) * (9628998157988035611047813005505753788297634505691473130060228157384173220309294343161937479104283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4017592567373838529695042445938579394783896138333830386376442079959924457668066243218264414936340958831872868574111603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH1) = N3.frac (-4017592567373838529695042445938579394783896138333830386376442079959924457668066243218264414936340958831872868574111603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4017592567373838529695042445938579394783896138333830386376442079959924457668066243218264414936340958831872868574111603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH1)) = N3.frac (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P02AtanDown ^ 2)) * q11EdgeS005G025082P02AtanH1)) = q11EdgeS005G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P02AtanDown ^ 2) 0 5 q11EdgeS005G025082P02AtanH1 q11EdgeS005G025082P02AtanH0 q11EdgeS005G025082P02AtanH1_exact hBridge33
theorem q11EdgeS005G025082P02AtanP0_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8a699520447c7cfc : q11EdgeS005G025082P02AtanP1 = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP1_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP1 = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a699520447c7cfc
  have hBridge2 : q11EdgeS005G025082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP0 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (417238896659349692041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (417238896659349692041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP0 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 0 q11EdgeS005G025082P02AtanP0 q11EdgeS005G025082P02AtanP1 q11EdgeS005G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1ecb0a05efbef3d : q11EdgeS005G025082P02AtanP2 = N3.frac (174088296885511491604995669866561538745681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP2_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP2 = N3.frac (174088296885511491604995669866561538745681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1ecb0a05efbef3d
  have hBridge2 : q11EdgeS005G025082P02AtanP1 = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a699520447c7cfc
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (417238896659349692041 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (174088296885511491604995669866561538745681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP1 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (174088296885511491604995669866561538745681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174088296885511491604995669866561538745681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (174088296885511491604995669866561538745681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP1 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 1 q11EdgeS005G025082P02AtanP1 q11EdgeS005G025082P02AtanP2 q11EdgeS005G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d65acda8f5ee0149 : q11EdgeS005G025082P02AtanP3 = N3.frac (72636408913816118091985842804425055485965019343715856768824921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP3_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP3 = N3.frac (72636408913816118091985842804425055485965019343715856768824921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d65acda8f5ee0149
  have hBridge2 : q11EdgeS005G025082P02AtanP2 = N3.frac (174088296885511491604995669866561538745681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1ecb0a05efbef3d
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174088296885511491604995669866561538745681 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (72636408913816118091985842804425055485965019343715856768824921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP2 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (72636408913816118091985842804425055485965019343715856768824921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72636408913816118091985842804425055485965019343715856768824921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (72636408913816118091985842804425055485965019343715856768824921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP2 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 2 q11EdgeS005G025082P02AtanP2 q11EdgeS005G025082P02AtanP3 q11EdgeS005G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c383fe5c6109e8a : q11EdgeS005G025082P02AtanP4 = N3.frac (30306735112497990107994604273400808028932284292326021717896295344460392990796153761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP4_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP4 = N3.frac (30306735112497990107994604273400808028932284292326021717896295344460392990796153761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c383fe5c6109e8a
  have hBridge2 : q11EdgeS005G025082P02AtanP3 = N3.frac (72636408913816118091985842804425055485965019343715856768824921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d65acda8f5ee0149
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72636408913816118091985842804425055485965019343715856768824921 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30306735112497990107994604273400808028932284292326021717896295344460392990796153761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP3 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (30306735112497990107994604273400808028932284292326021717896295344460392990796153761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30306735112497990107994604273400808028932284292326021717896295344460392990796153761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30306735112497990107994604273400808028932284292326021717896295344460392990796153761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP3 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 3 q11EdgeS005G025082P02AtanP3 q11EdgeS005G025082P02AtanP4 q11EdgeS005G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44d1a9b47beba81e : q11EdgeS005G025082P02AtanP5 = N3.frac (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP5_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP5 = N3.frac (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44d1a9b47beba81e
  have hBridge2 : q11EdgeS005G025082P02AtanP4 = N3.frac (30306735112497990107994604273400808028932284292326021717896295344460392990796153761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c383fe5c6109e8a
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30306735112497990107994604273400808028932284292326021717896295344460392990796153761 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP4 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP4 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 4 q11EdgeS005G025082P02AtanP4 q11EdgeS005G025082P02AtanP5 q11EdgeS005G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2cdcec7d274eefb : q11EdgeS005G025082P02AtanP6 = N3.frac (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanP6_exact : (q11EdgeS005G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P02AtanP6 = N3.frac (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d2cdcec7d274eefb
  have hBridge2 : q11EdgeS005G025082P02AtanP5 = N3.frac (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44d1a9b47beba81e
  have hBridge3 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20426426429 : Int) * (-20426426429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (417238896659349692041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P02AtanDown ^ 2) = (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanDown) := pow_two q11EdgeS005G025082P02AtanDown
  have hBridge10 : (q11EdgeS005G025082P02AtanDown ^ 2) = N3.frac (417238896659349692041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12645148719685833658072300728928341967256127698525312439834897751278194200950667490089166785722633916201 : Int) * (417238896659349692041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P02AtanP5 * (q11EdgeS005G025082P02AtanDown ^ 2)) = N3.frac (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P02AtanP5 * (q11EdgeS005G025082P02AtanDown ^ 2)) = q11EdgeS005G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P02AtanDown ^ 2) 5 q11EdgeS005G025082P02AtanP5 q11EdgeS005G025082P02AtanP6 q11EdgeS005G025082P02AtanP5_exact hBridge19
def q11EdgeS005G025082P02AtanSeries : QI := ⟨((-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501 : Rat) / (45045 * 2 ^ 507)), ((-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G025082P02AtanShifted : QI := ⟨((767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G025082P02AtanPositive : QI := ⟨((767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G025082P02AtanValue : QI := ⟨((-117237967093 : Rat) / 274877906944), ((-234475934185 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3575c33ffc9b30c9 : q11EdgeS005G025082P02AtanSeries.lo = N3.frac (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ee81dd389ed3f44 : q11EdgeS005G025082P02AtanSeries.hi = N3.frac (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanSeries_exact : atser q11EdgeS005G025082P02AtanRatio = q11EdgeS005G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P02AtanRatio q11EdgeS005G025082P02AtanDown q11EdgeS005G025082P02AtanUp q11EdgeS005G025082P02AtanH0 q11EdgeS005G025082P02AtanP6 q11EdgeS005G025082P02AtanSeries
    q11EdgeS005G025082P02AtanDown_exact q11EdgeS005G025082P02AtanUp_exact q11EdgeS005G025082P02AtanH0_exact q11EdgeS005G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02AtanDown = N3.frac (-20426426429) (549755813888) := by simp only [q11EdgeS005G025082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P02AtanUp = N3.frac (-40852852857) (1099511627776) := by simp only [q11EdgeS005G025082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P02AtanH0 = N3.frac (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7c186be6365cefd
  have hBridge7 : q11EdgeS005G025082P02AtanP6 = N3.frac (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d2cdcec7d274eefb
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20426426429 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20426426429 : Int) * (8733771301545065871585304890161909218019699084480083622697837103245571335589553358944009420268342551546445950261865404557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-178399736938721862053895991936426164540056304421851083834805164086872140006491281027439637553394240566933618379448986970483881836953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) = N3.frac (-178399736938721862053895991936426164540056304421851083834805164086872140006491281027439637553394240566933618379448986970483881836953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082P02AtanDown) = N3.frac (20426426429) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20426426429) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20426426429 : Int) * (5276047899895105616471228101038380644859656966234786094244614007064642510468259414543309570258462877204366262386511150656241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) = N3.frac (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat)) = N3.frac (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-178399736938721862053895991936426164540056304421851083834805164086872140006491281027439637553394240566933618379448986970483881836953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) - (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat))) = N3.frac (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-178399736938721862053895991936426164540056304421851083834805164086872140006491281027439637553394240566933618379448986970483881836953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (107770804263087331692034231401137860747523360050972195294639868344808806487265763270855525571056098475842648656207779980867841856193389 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-700934156642455329308833612151919317267451520696338035607411872074960557225642994623264128625393586479280876390800938255703337424338214946233143090760802731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) + (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat))) = N3.frac (-700934156642455329308833612151919317267451520696338035607411872074960557225642994623264128625393586479280876390800938255703337424338214946233143090760802731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-40852852857 : Int) * 549755813888 - (-20426426429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082P02AtanUp - q11EdgeS005G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-700934156642455329308833612151919317267451520696338035607411872074960557225642994623264128625393586479280876390800938255703337424338214946233143090760802731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) + (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P02AtanUp - q11EdgeS005G025082P02AtanDown)) = N3.frac (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082P02AtanSeries.lo = N3.frac (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3575c33ffc9b30c9
  have hBridge53 : q11EdgeS005G025082P02AtanSeries.hi = N3.frac (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ee81dd389ed3f44
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) - (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat))) = q11EdgeS005G025082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082P02AtanDown * q11EdgeS005G025082P02AtanH0) + (((-q11EdgeS005G025082P02AtanDown) * q11EdgeS005G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P02AtanUp - q11EdgeS005G025082P02AtanDown)) = q11EdgeS005G025082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5a7bd6dba53033c6 : q11EdgeS005G025082P02AtanShifted.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cb65ce0e19bd84c : q11EdgeS005G025082P02AtanShifted.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanShifted_exact : atanS q11EdgeS005G025082P02AtanReduced = q11EdgeS005G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P02AtanReduced q11EdgeS005G025082P02AtanRatio q11EdgeS005G025082P02AtanIndex q11EdgeS005G025082P02AtanSeries q11EdgeS005G025082P02AtanShifted
    q11EdgeS005G025082P02AtanIndex_exact q11EdgeS005G025082P02AtanRatio_exact q11EdgeS005G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P02AtanSeries.lo = N3.frac (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3575c33ffc9b30c9
  have hBridge9 : q11EdgeS005G025082P02AtanSeries.hi = N3.frac (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ee81dd389ed3f44
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-700934156642455330055685285695114525893248744306223410587748757228197870617497282252789157582145325946309668598219700693292892611858130213647287154180988501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G025082P02AtanSeries.lo) = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-700934156625289904083127573325920288066275595862055125043893363103958271428972478268877368083606576175021233343816758066205807965314111666878462815904620971 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G025082P02AtanSeries.hi) = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P02AtanShifted.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7bd6dba53033c6
  have hBridge21 : q11EdgeS005G025082P02AtanShifted.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cb65ce0e19bd84c
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G025082P02AtanSeries.lo) = q11EdgeS005G025082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G025082P02AtanSeries.hi) = q11EdgeS005G025082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_63cc9a32b634ef24 : q11EdgeS005G025082P02AtanPositive.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be5421d4b1547558 : q11EdgeS005G025082P02AtanPositive.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P02AtanPositive_exact : atanP q11EdgeS005G025082P02AtanMagnitude = q11EdgeS005G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P02AtanMagnitude q11EdgeS005G025082P02AtanReduced q11EdgeS005G025082P02AtanShifted q11EdgeS005G025082P02AtanPositive
    q11EdgeS005G025082P02AtanReduced_exact q11EdgeS005G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02AtanMagnitude = N3.frac (13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (13997217916737897689419 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P02AtanShifted.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7bd6dba53033c6
  have hBridge10 : q11EdgeS005G025082P02AtanShifted.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cb65ce0e19bd84c
  have hBridge11 : q11EdgeS005G025082P02AtanPositive.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63cc9a32b634ef24
  have hBridge12 : q11EdgeS005G025082P02AtanPositive.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be5421d4b1547558
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P02AtanShifted.lo = q11EdgeS005G025082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P02AtanShifted.hi = q11EdgeS005G025082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P02AtanValue_exact : atanI q11EdgeS005G025082P02AtanArgument = q11EdgeS005G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P02AtanArgument q11EdgeS005G025082P02AtanMagnitude q11EdgeS005G025082P02AtanPositive q11EdgeS005G025082P02AtanValue
    q11EdgeS005G025082P02AtanMagnitude_exact q11EdgeS005G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02AtanArgument = N3.frac (-13997217916737897689419) (30803548413650000000000) := by simp only [q11EdgeS005G025082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-13997217916737897689419 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P02AtanPositive.lo = N3.frac (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63cc9a32b634ef24
  have hBridge10 : q11EdgeS005G025082P02AtanPositive.hi = N3.frac (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be5421d4b1547558
  have hBridge11 : (-q11EdgeS005G025082P02AtanPositive.hi) = N3.frac (-153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-468951868372 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (-153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100410331162828771326159333461124303220242931767461378403225381185499766280528591806236845925581291571398200212144381154002882708754062183665053253009767811763723600658432 rfl
  have hInt14 : (-153536953563497901393867995411718595129435827150497894057858381065837381842556798570250851619997782776477094413788310900018162351874275915581613226275335617641180426460993 : Int) * 1099511627776 < ((-468951868372 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259574727266569936034055827411920627960417812773578302852328475445091900855820444631060276410405897781291474315506847846510279696298202294086859650465432188236276399341567 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P02AtanPositive.hi)) = N3.frac (-468951868372) 1099511627776 := root129_rdn_cert (-468951868372 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P02AtanPositive.lo) = N3.frac (-767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-468951868370 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 502051736106256688197475788818718688062708042195650824467937048508710063666008508622018893920133213312634035981807246819329914289981487139276049472840180526807595599527935 rfl
  have hInt19 : (-767684767815852484379519945224889219622301549667117596087351366906828123542585935102228364517025259733057984254807724641289791990235013753991542309795946534760929188881339 : Int) * 1099511627776 ≤ (-468951868370 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1297873556040736848603600015546505967840595680509547581809832234644248272015736673564466717759802733450814336656448898183235897735279835249483515044535819473192404400472064 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P02AtanPositive.lo)) = N3.frac (-468951868370) 1099511627776 := root129_rup_cert (-468951868370 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P02AtanValue.lo = N3.frac (-117237967093) (274877906944) := by simp only [q11EdgeS005G025082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P02AtanValue.hi = N3.frac (-234475934185) (549755813888) := by simp only [q11EdgeS005G025082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-468951868372 : Int) * 274877906944 = (-117237967093 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P02AtanPositive.hi)) = q11EdgeS005G025082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-468951868370 : Int) * 549755813888 = (-234475934185 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P02AtanPositive.lo)) = q11EdgeS005G025082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P02 : EV := ⟨⟨((96418592243 : Rat) / 1099511627776), ((48209296339 : Rat) / 549755813888)⟩, ⟨((-216223978313 : Rat) / 1099511627776), ((-432447954077 : Rat) / 2199023255552)⟩, ⟨((-117237967093 : Rat) / 274877906944), ((-234475934185 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082P02AtU_exact : edge q11EdgeS005G025082P02U q11EdgeS005G025082Y = q11EdgeS005G025082P02 := by
  refine q11Edge082_exact q11EdgeS005G025082P02U q11EdgeS005G025082Y q11EdgeS005G025082P02LogArgument q11EdgeS005G025082P02AtanArgument q11EdgeS005G025082P02LogValue q11EdgeS005G025082P02AtanValue q11EdgeS005G025082P02
    q11EdgeS005G025082P02LogArgument_exact q11EdgeS005G025082P02AtanArgument_exact q11EdgeS005G025082P02LogValue_exact q11EdgeS005G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P02U = N3.frac (-13997217916737897689419) (41187662129710700845000) := by simp only [q11EdgeS005G025082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (41187662129710700845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-13997217916737897689419 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P02LogValue.lo = N3.frac (-216223978313) (549755813888) := by simp only [q11EdgeS005G025082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P02LogValue.hi = N3.frac (-432447954077) (1099511627776) := by simp only [q11EdgeS005G025082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-216223978313 : Int) * (1099511627776 : Int) = (-216223978313 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) = N3.frac (-216223978313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-432447954077 : Int) * (2199023255552 : Int) = (-432447954077 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) = N3.frac (-432447954077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P02AtanValue.lo = N3.frac (-117237967093) (274877906944) := by simp only [q11EdgeS005G025082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P02AtanValue.hi = N3.frac (-234475934185) (549755813888) := by simp only [q11EdgeS005G025082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-432447954077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2631471209629 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2631471209629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-13997217916737897689419 : Int) * (-2631471209629 : Int) * (90572626865052247076103457341440000 : Int) = (36833275962798987038521860084215551 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (36833275962798987038521860084215551) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-117237967093 : Int) * (17689966184580517007051456512 : Int) = (-5642727180104892268780390625 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.lo) = N3.frac (-5642727180104892268780390625) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((36833275962798987038521860084215551 : Int) * 17689966184580517007051456512 + (-5642727180104892268780390625 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (7942512800661938622366260084215551 : Int) * 90572626865052247076103457341440000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.lo)) = N3.frac (7942512800661938622366260084215551) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-216223978313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1315735606089 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1315735606089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-13997217916737897689419 : Int) * (-1315735606089 : Int) * (45286313432526123538051728670720000 : Int) = (18416637999238947754143380647272291 : Int) * 41187662129710700845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (18416637999238947754143380647272291) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-234475934185 : Int) * (35379932369161034014102913024 : Int) = (-11285454360161653993164453125 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.hi) = N3.frac (-11285454360161653993164453125) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((18416637999238947754143380647272291 : Int) * 35379932369161034014102913024 + (-11285454360161653993164453125 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (3971256418232030642892880647272291 : Int) * 45286313432526123538051728670720000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.hi)) = N3.frac (3971256418232030642892880647272291) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (96418592243 : Int) * 90572626865052247076103457341440000 ≤ (7942512800661938622366260084215551 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7942512800661938622366260084215551 : Int) * 1099511627776 < ((96418592243 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.lo))) = N3.frac (96418592243) 1099511627776 := root129_rdn_cert (96418592243 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt83 : ((96418592678 : Int)-1) * 45286313432526123538051728670720000 < (3971256418232030642892880647272291 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3971256418232030642892880647272291 : Int) * 1099511627776 ≤ (96418592678 : Int) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.hi))) = N3.frac (96418592678) 1099511627776 := root129_rup_cert (96418592678 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P02.g.lo = N3.frac (96418592243) (1099511627776) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (96418592243 : Int) * 1099511627776 = (96418592243 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.lo))) = q11EdgeS005G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P02.g.hi = N3.frac (48209296339) (549755813888) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (96418592678 : Int) * 549755813888 = (48209296339 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P02AtanValue.hi))) = q11EdgeS005G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P02.l.lo = N3.frac (-216223978313) (1099511627776) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-216223978313 : Int) * 1099511627776 = (-216223978313 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.lo) = q11EdgeS005G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P02.l.hi = N3.frac (-432447954077) (2199023255552) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-432447954077 : Int) * 2199023255552 = (-432447954077 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P02LogValue.hi) = q11EdgeS005G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P02.a.lo = N3.frac (-117237967093) (274877906944) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-117237967093 : Int) * 274877906944 = (-117237967093 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P02AtanValue.lo = q11EdgeS005G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P02.a.hi = N3.frac (-234475934185) (549755813888) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-234475934185 : Int) * 549755813888 = (-234475934185 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P02AtanValue.hi = q11EdgeS005G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P02_exact : edge (q11EdgeS005G025082X - pinnedEdge 2) q11EdgeS005G025082Y = q11EdgeS005G025082P02 := by
  rw [q11EdgeS005G025082P02U_exact]
  exact q11EdgeS005G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
