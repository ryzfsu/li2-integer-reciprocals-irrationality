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

def q11EdgeS005G025082P08U : Rat := ((-44887964514020923323169 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082P08LogArgument : Rat := ((2963787953084081098478172989835184434412202561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082P08AtanArgument : Rat := ((-44887964514020923323169 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082P08U_exact : q11EdgeS005G025082X - pinnedEdge 8 = q11EdgeS005G025082P08U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (40 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-44887964514020923323169 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 8) = N3.frac (-44887964514020923323169) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P08U = N3.frac (-44887964514020923323169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-44887964514020923323169 : Int) * 41187662129710700845000 = (-44887964514020923323169 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 8) = q11EdgeS005G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P08LogArgument_exact : q11EdgeS005G025082P08U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P08LogArgument := by
  have hBridge1 : q11EdgeS005G025082P08U = N3.frac (-44887964514020923323169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44887964514020923323169 : Int) * (-44887964514020923323169 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (2014929358212001666971850489835184434412202561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08U * q11EdgeS005G025082P08U) = N3.frac (2014929358212001666971850489835184434412202561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08U ^ 2) = (q11EdgeS005G025082P08U * q11EdgeS005G025082P08U) := pow_two q11EdgeS005G025082P08U
  have hBridge8 : (q11EdgeS005G025082P08U ^ 2) = N3.frac (2014929358212001666971850489835184434412202561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2014929358212001666971850489835184434412202561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P08U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P08LogArgument = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 = (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P08U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P08AtanArgument_exact : q11EdgeS005G025082P08U / q11EdgeS005G025082Y = q11EdgeS005G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P08U = N3.frac (-44887964514020923323169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44887964514020923323169 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-44887964514020923323169 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08U / q11EdgeS005G025082Y) = N3.frac (-44887964514020923323169) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P08AtanArgument = N3.frac (-44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-44887964514020923323169 : Int) * 30803548413650000000000 = (-44887964514020923323169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P08U / q11EdgeS005G025082Y) = q11EdgeS005G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P08LogK : Int := 1
def q11EdgeS005G025082P08LogDown : Rat := ((960467505367 : Rat) / 1099511627776)
def q11EdgeS005G025082P08LogUp : Rat := ((120058438171 : Rat) / 137438953472)
def q11EdgeS005G025082P08LogY : Rat := ((-139044122409 : Rat) / 2059979133143)
theorem q11EdgeS005G025082P08LogK_exact : logRed q11EdgeS005G025082P08LogArgument = q11EdgeS005G025082P08LogK := by
  have hBridge1 : q11EdgeS005G025082P08LogArgument = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (542825330063423505899416916628439310237495041 : Int) * 2963787953084081098478172989835184434412202561 + (-948359394198697058677235449619617617131684725 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P08LogArgument.num = (2963787953084081098478172989835184434412202561 : Int) ∧ q11EdgeS005G025082P08LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (542825330063423505899416916628439310237495041) (-948359394198697058677235449619617617131684725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 2963787953084081098478172989835184434412202561 := by decide +kernel
  have hInt6 : (2963787953084081098478172989835184434412202561 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2963787953084081098478172989835184434412202561 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3392847023422410050397629387402167428050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2963787953084081098478172989835184434412202561 : Int) * 1 * (3392847023422410050397629387402167428050000000 : Int) = (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P08LogArgument / pow2z (1 : Int)) = N3.frac (2963787953084081098478172989835184434412202561) (3392847023422410050397629387402167428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3392847023422410050397629387402167428050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2963787953084081098478172989835184434412202561 : Int) * 3 ≤ (4 : Int) * 3392847023422410050397629387402167428050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3392847023422410050397629387402167428050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3392847023422410050397629387402167428050000000 ≤ (2963787953084081098478172989835184434412202561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 150 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2963787953084081098478172989835184434412202561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G025082P08LogDown_exact : rdn (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK) = q11EdgeS005G025082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogArgument = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392847023422410050397629387402167428050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2963787953084081098478172989835184434412202561 : Int) * 1 * (3392847023422410050397629387402167428050000000 : Int) = (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK) = N3.frac (2963787953084081098478172989835184434412202561) (3392847023422410050397629387402167428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3392847023422410050397629387402167428050000000 : Nat) := by decide +kernel
  have hInt17 : (960467505367 : Int) * 3392847023422410050397629387402167428050000000 ≤ (2963787953084081098478172989835184434412202561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2963787953084081098478172989835184434412202561 : Int) * 1099511627776 < ((960467505367 : Int)+1) * 3392847023422410050397629387402167428050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK)) = N3.frac (960467505367) 1099511627776 := root129_rdn_cert (960467505367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P08LogDown = N3.frac (960467505367) (1099511627776) := by simp only [q11EdgeS005G025082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (960467505367 : Int) * 1099511627776 = (960467505367 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK)) = q11EdgeS005G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P08LogUp_exact : rup (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK) = q11EdgeS005G025082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogArgument = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3392847023422410050397629387402167428050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2963787953084081098478172989835184434412202561 : Int) * 1 * (3392847023422410050397629387402167428050000000 : Int) = (2963787953084081098478172989835184434412202561 : Int) * 1696423511711205025198814693701083714025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK) = N3.frac (2963787953084081098478172989835184434412202561) (3392847023422410050397629387402167428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3392847023422410050397629387402167428050000000 : Nat) := by decide +kernel
  have hInt17 : ((960467505368 : Int)-1) * 3392847023422410050397629387402167428050000000 < (2963787953084081098478172989835184434412202561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2963787953084081098478172989835184434412202561 : Int) * 1099511627776 ≤ (960467505368 : Int) * 3392847023422410050397629387402167428050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK)) = N3.frac (960467505368) 1099511627776 := root129_rup_cert (960467505368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P08LogUp = N3.frac (120058438171) (137438953472) := by simp only [q11EdgeS005G025082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (960467505368 : Int) * 137438953472 = (120058438171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P08LogArgument / pow2z q11EdgeS005G025082P08LogK)) = q11EdgeS005G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P08LogY_exact : logCoordinate q11EdgeS005G025082P08LogDown = q11EdgeS005G025082P08LogY := by
  have hBridge1 : q11EdgeS005G025082P08LogDown = N3.frac (960467505367) (1099511627776) := by simp only [q11EdgeS005G025082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((960467505367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-139044122409 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P08LogDown - (1 : Rat)) = N3.frac (-139044122409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((960467505367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2059979133143 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P08LogDown + (1 : Rat)) = N3.frac (2059979133143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-139044122409 : Int) * 1099511627776 * (2059979133143 : Int) = (-139044122409 : Int) * 1099511627776 * (2059979133143 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P08LogDown - (1 : Rat)) / (q11EdgeS005G025082P08LogDown + (1 : Rat))) = N3.frac (-139044122409) (2059979133143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P08LogDown = ((q11EdgeS005G025082P08LogDown - (1 : Rat)) / (q11EdgeS005G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P08LogDown = N3.frac (-139044122409) (2059979133143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-139044122409 : Int) * 2059979133143 = (-139044122409 : Int) * 2059979133143 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P08LogDown = q11EdgeS005G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P08LogH0 : Rat := ((530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188 : Rat) / 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865)
def q11EdgeS005G025082P08LogH1 : Rat := ((125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249 : Rat) / 374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155)
def q11EdgeS005G025082P08LogH2 : Rat := ((5903148014983196888926319023652362483352039897594804468403302667992149386848 : Rat) / 29419660476920845131153372390862093017216903119927139063301051162549435746865)
def q11EdgeS005G025082P08LogH3 : Rat := ((198786047163844005688143479508381194982651335631895 : Rat) / 1386570671192552339580968090513714405581499319991277)
def q11EdgeS005G025082P08LogH4 : Rat := ((46852653730618843715312468 : Rat) / 420107888869473986384786451)
def q11EdgeS005G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P08LogP1 : Rat := ((19333267976488975963281 : Rat) / 4243514028984585721058449)
def q11EdgeS005G025082P08LogP2 : Rat := ((373775250650734143240107715871178581860284961 : Rat) / 18007411314188991423129455720957329942616874285601)
def q11EdgeS005G025082P08LogP3 : Rat := ((7226297083809978685631311331823431722898851941905617287762132517041 : Rat) / 76414702537456740600398369846395046797965982129680880683898834188440092849)
def q11EdgeS005G025082P08LogP4 : Rat := ((139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521 : Rat) / 324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201)
def q11EdgeS005G025082P08LogP5 : Rat := ((2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401 : Rat) / 1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249)
def q11EdgeS005G025082P08LogP6 : Rat := ((52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681 : Rat) / 5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801)
theorem q11EdgeS005G025082P08LogH6_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 6 0 = q11EdgeS005G025082P08LogH6 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P08LogH5_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 5 1 = q11EdgeS005G025082P08LogH5 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4243514028984585721058449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH6)) = q11EdgeS005G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 5 0 q11EdgeS005G025082P08LogH6 q11EdgeS005G025082P08LogH5 q11EdgeS005G025082P08LogH6_exact hBridge32
theorem q11EdgeS005G025082P08LogH4_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 4 2 = q11EdgeS005G025082P08LogH4 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH4 = N3.frac (46852653730618843715312468) (420107888869473986384786451) := by simp only [q11EdgeS005G025082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46678654318830442931642939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (1 : Int) * (46678654318830442931642939 : Int) = (19333267976488975963281 : Int) * 4243514028984585721058449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH5) = N3.frac (19333267976488975963281) (46678654318830442931642939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46678654318830442931642939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (420107888869473986384786451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46678654318830442931642939 + (19333267976488975963281 : Int) * 9) * (420107888869473986384786451 : Int) = (46852653730618843715312468 : Int) * 9 * 46678654318830442931642939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH5)) = N3.frac (46852653730618843715312468) (420107888869473986384786451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420107888869473986384786451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (420107888869473986384786451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46852653730618843715312468 : Int) * 420107888869473986384786451 = (46852653730618843715312468 : Int) * 420107888869473986384786451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH5)) = q11EdgeS005G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 4 1 q11EdgeS005G025082P08LogH5 q11EdgeS005G025082P08LogH4 q11EdgeS005G025082P08LogH5_exact hBridge32
theorem q11EdgeS005G025082P08LogH3_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 3 3 = q11EdgeS005G025082P08LogH3 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH3 = N3.frac (198786047163844005688143479508381194982651335631895) (1386570671192552339580968090513714405581499319991277) := by simp only [q11EdgeS005G025082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH4 = N3.frac (46852653730618843715312468) (420107888869473986384786451) := by simp only [q11EdgeS005G025082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (420107888869473986384786451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (198081524456078905654424012930530629368785617141611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (46852653730618843715312468 : Int) * (198081524456078905654424012930530629368785617141611 : Int) = (100646101109300004817066653978652230552245498612 : Int) * 4243514028984585721058449 * 420107888869473986384786451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH4) = N3.frac (100646101109300004817066653978652230552245498612) (198081524456078905654424012930530629368785617141611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (198081524456078905654424012930530629368785617141611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1386570671192552339580968090513714405581499319991277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 198081524456078905654424012930530629368785617141611 + (100646101109300004817066653978652230552245498612 : Int) * 7) * (1386570671192552339580968090513714405581499319991277 : Int) = (198786047163844005688143479508381194982651335631895 : Int) * 7 * 198081524456078905654424012930530629368785617141611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH4)) = N3.frac (198786047163844005688143479508381194982651335631895) (1386570671192552339580968090513714405581499319991277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1386570671192552339580968090513714405581499319991277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1386570671192552339580968090513714405581499319991277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (198786047163844005688143479508381194982651335631895 : Int) * 1386570671192552339580968090513714405581499319991277 = (198786047163844005688143479508381194982651335631895 : Int) * 1386570671192552339580968090513714405581499319991277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH4)) = q11EdgeS005G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 3 2 q11EdgeS005G025082P08LogH4 q11EdgeS005G025082P08LogH3 q11EdgeS005G025082P08LogH4_exact hBridge32
theorem q11EdgeS005G025082P08LogH2_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 2 4 = q11EdgeS005G025082P08LogH2 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH2 = N3.frac (5903148014983196888926319023652362483352039897594804468403302667992149386848) (29419660476920845131153372390862093017216903119927139063301051162549435746865) := by simp only [q11EdgeS005G025082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH3 = N3.frac (198786047163844005688143479508381194982651335631895) (1386570671192552339580968090513714405581499319991277) := by simp only [q11EdgeS005G025082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1386570671192552339580968090513714405581499319991277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5883932095384169026230674478172418603443380623985427812660210232509887149373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (198786047163844005688143479508381194982651335631895 : Int) * (5883932095384169026230674478172418603443380623985427812660210232509887149373 : Int) = (3843183919805572539128909095988775981731854721875331148618487096452447495 : Int) * 4243514028984585721058449 * 1386570671192552339580968090513714405581499319991277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH3) = N3.frac (3843183919805572539128909095988775981731854721875331148618487096452447495) (5883932095384169026230674478172418603443380623985427812660210232509887149373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5883932095384169026230674478172418603443380623985427812660210232509887149373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29419660476920845131153372390862093017216903119927139063301051162549435746865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5883932095384169026230674478172418603443380623985427812660210232509887149373 + (3843183919805572539128909095988775981731854721875331148618487096452447495 : Int) * 5) * (29419660476920845131153372390862093017216903119927139063301051162549435746865 : Int) = (5903148014983196888926319023652362483352039897594804468403302667992149386848 : Int) * 5 * 5883932095384169026230674478172418603443380623985427812660210232509887149373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH3)) = N3.frac (5903148014983196888926319023652362483352039897594804468403302667992149386848) (29419660476920845131153372390862093017216903119927139063301051162549435746865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29419660476920845131153372390862093017216903119927139063301051162549435746865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29419660476920845131153372390862093017216903119927139063301051162549435746865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5903148014983196888926319023652362483352039897594804468403302667992149386848 : Int) * 29419660476920845131153372390862093017216903119927139063301051162549435746865 = (5903148014983196888926319023652362483352039897594804468403302667992149386848 : Int) * 29419660476920845131153372390862093017216903119927139063301051162549435746865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH3)) = q11EdgeS005G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 2 3 q11EdgeS005G025082P08LogH3 q11EdgeS005G025082P08LogH2 q11EdgeS005G025082P08LogH3_exact hBridge32
theorem q11EdgeS005G025082P08LogH1_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 1 5 = q11EdgeS005G025082P08LogH1 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH1 = N3.frac (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249) (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155) := by simp only [q11EdgeS005G025082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH2 = N3.frac (5903148014983196888926319023652362483352039897594804468403302667992149386848) (29419660476920845131153372390862093017216903119927139063301051162549435746865) := by simp only [q11EdgeS005G025082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29419660476920845131153372390862093017216903119927139063301051162549435746865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (5903148014983196888926319023652362483352039897594804468403302667992149386848 : Int) * (124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385 : Int) = (114127142478549106077798764323329435362557755454612401687726039433686330010239732552227654312328288 : Int) * 4243514028984585721058449 * 29419660476920845131153372390862093017216903119927139063301051162549435746865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH2) = N3.frac (114127142478549106077798764323329435362557755454612401687726039433686330010239732552227654312328288) (124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385 + (114127142478549106077798764323329435362557755454612401687726039433686330010239732552227654312328288 : Int) * 3) * (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 : Int) = (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249 : Int) * 3 * 124842741961776954183628699458732719926110005035926849399508713047988390285353792054590101484633512385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH2)) = N3.frac (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249) (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249 : Int) * 374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 = (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249 : Int) * 374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH2)) = q11EdgeS005G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 1 4 q11EdgeS005G025082P08LogH2 q11EdgeS005G025082P08LogH1 q11EdgeS005G025082P08LogH2_exact hBridge32
theorem q11EdgeS005G025082P08LogH0_exact : hsum (q11EdgeS005G025082P08LogY ^ 2) 0 6 = q11EdgeS005G025082P08LogH0 := by
  have hBridge1 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge8 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P08LogH0 = N3.frac (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188) (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865) := by simp only [q11EdgeS005G025082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P08LogH1 = N3.frac (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249) (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155) := by simp only [q11EdgeS005G025082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19333267976488975963281 : Int) * (125185123389212601501862095751702708232197678302290686604571891166289449275384511252246784447570497249 : Int) * (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) = (806745845717828362923097011822705540707809745192333975714232086622108841348040018164457514880141433489091117118828645171323 : Int) * 4243514028984585721058449 * 374528225885330862550886098376198159778330015107780548198526139143965170856061376163770304453900537155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH1) = N3.frac (806745845717828362923097011822705540707809745192333975714232086622108841348040018164457514880141433489091117118828645171323) (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 + (806745845717828362923097011822705540707809745192333975714232086622108841348040018164457514880141433489091117118828645171323 : Int) * 1) * (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) = (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188 : Int) * 1 * 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH1)) = N3.frac (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188) (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188 : Int) * 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 = (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188 : Int) * 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P08LogY ^ 2) * q11EdgeS005G025082P08LogH1)) = q11EdgeS005G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 0 5 q11EdgeS005G025082P08LogH1 q11EdgeS005G025082P08LogH0 q11EdgeS005G025082P08LogH1_exact hBridge32
theorem q11EdgeS005G025082P08LogP0_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P08LogP0 := by
  have hBridge1 : q11EdgeS005G025082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P08LogP1_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P08LogP1 := by
  have hBridge1 : q11EdgeS005G025082P08LogP1 = N3.frac (19333267976488975963281) (4243514028984585721058449) := by simp only [q11EdgeS005G025082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19333267976488975963281 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 1 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP0 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19333267976488975963281 : Int) * 4243514028984585721058449 = (19333267976488975963281 : Int) * 4243514028984585721058449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP0 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 0 q11EdgeS005G025082P08LogP0 q11EdgeS005G025082P08LogP1 q11EdgeS005G025082P08LogP0_exact hBridge19
theorem q11EdgeS005G025082P08LogP2_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P08LogP2 := by
  have hBridge1 : q11EdgeS005G025082P08LogP2 = N3.frac (373775250650734143240107715871178581860284961) (18007411314188991423129455720957329942616874285601) := by simp only [q11EdgeS005G025082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP1 = N3.frac (19333267976488975963281) (4243514028984585721058449) := by simp only [q11EdgeS005G025082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18007411314188991423129455720957329942616874285601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19333267976488975963281 : Int) * (19333267976488975963281 : Int) * (18007411314188991423129455720957329942616874285601 : Int) = (373775250650734143240107715871178581860284961 : Int) * 4243514028984585721058449 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP1 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (373775250650734143240107715871178581860284961) (18007411314188991423129455720957329942616874285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18007411314188991423129455720957329942616874285601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18007411314188991423129455720957329942616874285601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (373775250650734143240107715871178581860284961 : Int) * 18007411314188991423129455720957329942616874285601 = (373775250650734143240107715871178581860284961 : Int) * 18007411314188991423129455720957329942616874285601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP1 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 1 q11EdgeS005G025082P08LogP1 q11EdgeS005G025082P08LogP2 q11EdgeS005G025082P08LogP1_exact hBridge19
theorem q11EdgeS005G025082P08LogP3_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P08LogP3 := by
  have hBridge1 : q11EdgeS005G025082P08LogP3 = N3.frac (7226297083809978685631311331823431722898851941905617287762132517041) (76414702537456740600398369846395046797965982129680880683898834188440092849) := by simp only [q11EdgeS005G025082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP2 = N3.frac (373775250650734143240107715871178581860284961) (18007411314188991423129455720957329942616874285601) := by simp only [q11EdgeS005G025082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (18007411314188991423129455720957329942616874285601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76414702537456740600398369846395046797965982129680880683898834188440092849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (373775250650734143240107715871178581860284961 : Int) * (19333267976488975963281 : Int) * (76414702537456740600398369846395046797965982129680880683898834188440092849 : Int) = (7226297083809978685631311331823431722898851941905617287762132517041 : Int) * 18007411314188991423129455720957329942616874285601 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP2 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (7226297083809978685631311331823431722898851941905617287762132517041) (76414702537456740600398369846395046797965982129680880683898834188440092849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76414702537456740600398369846395046797965982129680880683898834188440092849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76414702537456740600398369846395046797965982129680880683898834188440092849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7226297083809978685631311331823431722898851941905617287762132517041 : Int) * 76414702537456740600398369846395046797965982129680880683898834188440092849 = (7226297083809978685631311331823431722898851941905617287762132517041 : Int) * 76414702537456740600398369846395046797965982129680880683898834188440092849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP2 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 2 q11EdgeS005G025082P08LogP2 q11EdgeS005G025082P08LogP3 q11EdgeS005G025082P08LogP2_exact hBridge19
theorem q11EdgeS005G025082P08LogP4_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P08LogP4 := by
  have hBridge1 : q11EdgeS005G025082P08LogP4 = N3.frac (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521) (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201) := by simp only [q11EdgeS005G025082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP3 = N3.frac (7226297083809978685631311331823431722898851941905617287762132517041) (76414702537456740600398369846395046797965982129680880683898834188440092849) := by simp only [q11EdgeS005G025082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (76414702537456740600398369846395046797965982129680880683898834188440092849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7226297083809978685631311331823431722898851941905617287762132517041 : Int) * (19333267976488975963281 : Int) * (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 : Int) = (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521 : Int) * 76414702537456740600398369846395046797965982129680880683898834188440092849 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP3 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521) (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521 : Int) * 324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 = (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521 : Int) * 324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP3 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 3 q11EdgeS005G025082P08LogP3 q11EdgeS005G025082P08LogP4 q11EdgeS005G025082P08LogP3_exact hBridge19
theorem q11EdgeS005G025082P08LogP5_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P08LogP5 := by
  have hBridge1 : q11EdgeS005G025082P08LogP5 = N3.frac (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401) (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249) := by simp only [q11EdgeS005G025082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP4 = N3.frac (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521) (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201) := by simp only [q11EdgeS005G025082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139707937999019134569669068231794510946836453692520882718025909961245454899330896122771521 : Int) * (19333267976488975963281 : Int) * (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 : Int) = (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401 : Int) * 324266862238381699178256362230474597210675337755654154284438215709060753987931927414519744115931201 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP4 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401) (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401 : Int) * 1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 = (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401 : Int) * 1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP4 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 4 q11EdgeS005G025082P08LogP4 q11EdgeS005G025082P08LogP5 q11EdgeS005G025082P08LogP4_exact hBridge19
theorem q11EdgeS005G025082P08LogP6_exact : (q11EdgeS005G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P08LogP6 := by
  have hBridge1 : q11EdgeS005G025082P08LogP6 = N3.frac (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681) (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801) := by simp only [q11EdgeS005G025082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P08LogP5 = N3.frac (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401) (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249) := by simp only [q11EdgeS005G025082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge10 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge9.trans hBridge8
  have hInt11 : (1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2701011003777743977348090142722866663545086085064498586887528511004261299106802887525644577128108648520448520401 : Int) * (19333267976488975963281 : Int) * (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 : Int) = (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681 : Int) * 1376030979043384742853744738694868142225949372702622816075925900599958345609676314660582779101109731080958521646812983767249 * 4243514028984585721058449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P08LogP5 * (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681) (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681 : Int) * 5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 = (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681 : Int) * 5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P08LogP5 * (q11EdgeS005G025082P08LogY ^ 2)) = q11EdgeS005G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08LogY ^ 2) 5 q11EdgeS005G025082P08LogP5 q11EdgeS005G025082P08LogP6 q11EdgeS005G025082P08LogP5_exact hBridge19
def q11EdgeS005G025082P08LogPositive : QI := ⟨((613468055065 : Rat) / 1099511627776), ((613468055067 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P08LogPositive_exact : logPos q11EdgeS005G025082P08LogArgument q11EdgeS005G025082P08LogK = q11EdgeS005G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P08LogArgument q11EdgeS005G025082P08LogK q11EdgeS005G025082P08LogDown q11EdgeS005G025082P08LogUp q11EdgeS005G025082P08LogY q11EdgeS005G025082P08LogH0 q11EdgeS005G025082P08LogP6 q11EdgeS005G025082P08LogPositive
    q11EdgeS005G025082P08LogDown_exact q11EdgeS005G025082P08LogUp_exact q11EdgeS005G025082P08LogY_exact q11EdgeS005G025082P08LogH0_exact q11EdgeS005G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08LogDown = N3.frac (960467505367) (1099511627776) := by simp only [q11EdgeS005G025082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P08LogUp = N3.frac (120058438171) (137438953472) := by simp only [q11EdgeS005G025082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P08LogY = N3.frac (-139044122409) (2059979133143) := by simp only [q11EdgeS005G025082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P08LogH0 = N3.frac (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188) (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865) := by simp only [q11EdgeS005G025082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P08LogP6 = N3.frac (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681) (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801) := by simp only [q11EdgeS005G025082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (960467505367 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2059979133143 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-139044122409 : Int) * 1 < (0 : Int) * 2059979133143 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082P08LogY) = N3.frac (139044122409) (2059979133143) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-139044122409) (2059979133143))
  have hInt18 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-139044122409 : Int) * (530578672777420954361614821409346940297698318235702118164945703817606071901073421162488827468807387899658121951141827395562188 : Int) * (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) = (-73773845925268475189577973678949909863502779861718402232187292894453877270754508110613507605667736072363609317825614165708498531643870892 : Int) * 2059979133143 * 529771926931703125998691724397524234756990508490509784189231471730983963059725381144324369953927246466169030834022998750390865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0) = N3.frac (-73773845925268475189577973678949909863502779861718402232187292894453877270754508110613507605667736072363609317825614165708498531643870892) (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-73773845925268475189577973678949909863502779861718402232187292894453877270754508110613507605667736072363609317825614165708498531643870892 : Int) * (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) = (-147547691850536950379155947357899819727005559723436804464374585788907754541509016221227015211335472144727218635651228331416997063287741784 : Int) * 1 * 1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) = N3.frac (-147547691850536950379155947357899819727005559723436804464374585788907754541509016221227015211335472144727218635651228331416997063287741784) (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12028644087716739635427965973826125783466896614783982933533171113228035692065499432954458916107798641688677551201894787037557850485020983144265307902314727495543 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (139044122409 : Int) * (52219369543480602116195503652418046130617713939573363419188390779124241102831369946570451588576969339580677987577149349065250155395681 : Int) * (12028644087716739635427965973826125783466896614783982933533171113228035692065499432954458916107798641688677551201894787037557850485020983144265307902314727495543 : Int) = (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 2059979133143 * 5839206763887997630601233043000028029079017183726823448487929591126718350371939767047762385960037110966401349626534976187529832075344724939740936801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) = N3.frac (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529) (12028644087716739635427965973826125783466896614783982933533171113228035692065499432954458916107798641688677551201894787037557850485020983144265307902314727495543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2059979133143 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-139044122409 : Int) * (-139044122409 : Int) * (4243514028984585721058449 : Int) = (19333267976488975963281 : Int) * 2059979133143 * 2059979133143 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) = N3.frac (19333267976488975963281) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082P08LogY ^ 2) = (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogY) := pow_two q11EdgeS005G025082P08LogY
  have hBridge39 : (q11EdgeS005G025082P08LogY ^ 2) = N3.frac (19333267976488975963281) (4243514028984585721058449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4243514028984585721058449 - (19333267976488975963281 : Int) * 1) * (4243514028984585721058449 : Int) = (4224180761008096745095168 : Int) * 1 * 4243514028984585721058449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2)) = N3.frac (4224180761008096745095168) (4243514028984585721058449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12028644087716739635427965973826125783466896614783982933533171113228035692065499432954458916107798641688677551201894787037557850485020983144265307902314727495543 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4243514028984585721058449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11973842100978101654530025232639910364457380725492221042541815522817697437504519133956180315411696644840010391362444234337862830105156743193220909857706371710976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4224180761008096745095168 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 4243514028984585721058449 * (11973842100978101654530025232639910364457380725492221042541815522817697437504519133956180315411696644840010391362444234337862830105156743193220909857706371710976 : Int) = (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 12028644087716739635427965973826125783466896614783982933533171113228035692065499432954458916107798641688677551201894787037557850485020983144265307902314727495543 * (4224180761008096745095168 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))) = N3.frac (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529) (11973842100978101654530025232639910364457380725492221042541815522817697437504519133956180315411696644840010391362444234337862830105156743193220909857706371710976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11973842100978101654530025232639910364457380725492221042541815522817697437504519133956180315411696644840010391362444234337862830105156743193220909857706371710976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * (5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 : Int) = (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 1 * 11973842100978101654530025232639910364457380725492221042541815522817697437504519133956180315411696644840010391362444234337862830105156743193220909857706371710976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2)))) = N3.frac (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529) (5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G025082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G025082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((120058438171 : Int) * 1099511627776 - (960467505367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (960467505367 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (960467505367 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (960467505367 : Int) = (1 : Int) * 1099511627776 * (960467505367 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) / q11EdgeS005G025082P08LogDown) = N3.frac (1) (960467505367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-147547691850536950379155947357899819727005559723436804464374585788907754541509016221227015211335472144727218635651228331416997063287741784 : Int) * 5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 - (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695) * (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) = (-311634060623097460087386407334615485790569225204142272040100941458968950162669852210550783242415404068492844216683634305092015172733884372195299045371136102528521 : Int) * 1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 * 5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) = N3.frac (-311634060623097460087386407334615485790569225204142272040100941458968950162669852210550783242415404068492844216683634305092015172733884372195299045371136102528521) (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-311634060623097460087386407334615485790569225204142272040100941458968950162669852210550783242415404068492844216683634305092015172733884372195299045371136102528521 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) * (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Int) = (122646871207596692202689642029265480949621961730550089671581118850347138422905009190488691838951408745494586824237007554842892021300581611985593750432547634147877738045035635271 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogK : Rat) * L2.lo)) = N3.frac (122646871207596692202689642029265480949621961730550089671581118850347138422905009190488691838951408745494586824237007554842892021300581611985593750432547634147877738045035635271) (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-147547691850536950379155947357899819727005559723436804464374585788907754541509016221227015211335472144727218635651228331416997063287741784 : Int) * 5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 + (7260796410924523288561312051222221395026218219797784372493473386924277861721314159336105660424504630970895678835888935422703312335043340793915529 : Int) * 1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695) * (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) = (-311634060623091869274149995451683293580289784093668101852071697165002130188161920516597257830512715267134317348117786715419311538253608890644801061998724787571191 : Int) * 1091319114804266541259408284576499837050039738939759126676293054211766453918207824585320592992100684023867790213583135277155546315125938695 * 5986921050489050827265012616319955182228690362746110521270907761408848718752259566978090157705848322420005195681222117168931415052578371596610454928853185855488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) = N3.frac (-311634060623091869274149995451683293580289784093668101852071697165002130188161920516597257830512715267134317348117786715419311538253608890644801061998724787571191) (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (960467505367 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-311634060623091869274149995451683293580289784093668101852071697165002130188161920516597257830512715267134317348117786715419311538253608890644801061998724787571191 : Int) * 960467505367 + (1 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) * (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) = (-311634060620692033161466990402863482644191209752405125957417415865447723866829956623877337873763783832343200945316254892113005786705435083372619702988765917186551 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 * 960467505367 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) / q11EdgeS005G025082P08LogDown)) = N3.frac (-311634060620692033161466990402863482644191209752405125957417415865447723866829956623877337873763783832343200945316254892113005786705435083372619702988765917186551) (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-311634060620692033161466990402863482644191209752405125957417415865447723866829956623877337873763783832343200945316254892113005786705435083372619702988765917186551 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880) * (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Int) = (122646871207826091590833599313829526637762358355021785459758758943499993232335054802329498049027859109553673431415135894334804041637278218043020006343193391671096372187683233209 : Int) * 2304964604438284568497029857283182745158045789657252550689299488142406756719619933286564710716751604131702000337270515110038594795242673064695025147608476554362880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) / q11EdgeS005G025082P08LogDown)) + ((q11EdgeS005G025082P08LogK : Rat) * L2.hi)) = N3.frac (122646871207826091590833599313829526637762358355021785459758758943499993232335054802329498049027859109553673431415135894334804041637278218043020006343193391671096372187683233209) (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (613468055065 : Int) * 219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 ≤ (122646871207596692202689642029265480949621961730550089671581118850347138422905009190488691838951408745494586824237007554842892021300581611985593750432547634147877738045035635271 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (122646871207596692202689642029265480949621961730550089671581118850347138422905009190488691838951408745494586824237007554842892021300581611985593750432547634147877738045035635271 : Int) * 1099511627776 < ((613468055065 : Int)+1) * 219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogK : Rat) * L2.lo))) = N3.frac (613468055065) 1099511627776 := root129_rdn_cert (613468055065 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((613468055067 : Int)-1) * 219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 < (122646871207826091590833599313829526637762358355021785459758758943499993232335054802329498049027859109553673431415135894334804041637278218043020006343193391671096372187683233209 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (122646871207826091590833599313829526637762358355021785459758758943499993232335054802329498049027859109553673431415135894334804041637278218043020006343193391671096372187683233209 : Int) * 1099511627776 ≤ (613468055067 : Int) * 219818554347828347062781320312803530231289462056851630276613186659088779136621468857437583038020286954088401826598216544154986838840739542455198778878066688000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) / q11EdgeS005G025082P08LogDown)) + ((q11EdgeS005G025082P08LogK : Rat) * L2.hi))) = N3.frac (613468055067) 1099511627776 := root129_rup_cert (613468055067 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082P08LogPositive.lo = N3.frac (613468055065) (1099511627776) := by simp only [q11EdgeS005G025082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082P08LogPositive.hi = N3.frac (613468055067) (1099511627776) := by simp only [q11EdgeS005G025082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (613468055065 : Int) * 1099511627776 = (613468055065 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogK : Rat) * L2.lo))) = q11EdgeS005G025082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (613468055067 : Int) * 1099511627776 = (613468055067 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082P08LogY * q11EdgeS005G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P08LogY) * q11EdgeS005G025082P08LogP6) / ((1 : Rat) - (q11EdgeS005G025082P08LogY ^ 2))))) + ((q11EdgeS005G025082P08LogUp - q11EdgeS005G025082P08LogDown) / q11EdgeS005G025082P08LogDown)) + ((q11EdgeS005G025082P08LogK : Rat) * L2.hi))) = q11EdgeS005G025082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082P08LogValue : QI := ⟨((613468055065 : Rat) / 1099511627776), ((613468055067 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P08LogValue_exact : logI q11EdgeS005G025082P08LogArgument = q11EdgeS005G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P08LogArgument q11EdgeS005G025082P08LogK q11EdgeS005G025082P08LogPositive q11EdgeS005G025082P08LogValue q11EdgeS005G025082P08LogK_exact q11EdgeS005G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08LogArgument = N3.frac (2963787953084081098478172989835184434412202561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (2963787953084081098478172989835184434412202561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P08LogPositive.lo = N3.frac (613468055065) (1099511627776) := by simp only [q11EdgeS005G025082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P08LogPositive.hi = N3.frac (613468055067) (1099511627776) := by simp only [q11EdgeS005G025082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P08LogValue.lo = N3.frac (613468055065) (1099511627776) := by simp only [q11EdgeS005G025082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P08LogValue.hi = N3.frac (613468055067) (1099511627776) := by simp only [q11EdgeS005G025082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (613468055065 : Int) * 1099511627776 = (613468055065 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P08LogPositive.lo = q11EdgeS005G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (613468055067 : Int) * 1099511627776 = (613468055067 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P08LogPositive.hi = q11EdgeS005G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P08AtanMagnitude : Rat := ((44887964514020923323169 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P08AtanReduced : Rat := ((30803548413650000000000 : Rat) / 44887964514020923323169)
def q11EdgeS005G025082P08AtanRatio : Rat := ((-11449699887462769969507 : Rat) / 271962503297033693292676)
def q11EdgeS005G025082P08AtanDown : Rat := ((-23144878445 : Rat) / 549755813888)
def q11EdgeS005G025082P08AtanUp : Rat := ((-46289756889 : Rat) / 1099511627776)
def q11EdgeS005G025082P08AtanIndex : Nat := 3
theorem q11EdgeS005G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P08AtanArgument = q11EdgeS005G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P08AtanArgument = N3.frac (-44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-44887964514020923323169 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P08AtanArgument) = N3.frac (44887964514020923323169) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-44887964514020923323169) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082P08AtanMagnitude = N3.frac (44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (44887964514020923323169 : Int) * 30803548413650000000000 = (44887964514020923323169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P08AtanArgument) = q11EdgeS005G025082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P08AtanMagnitude = q11EdgeS005G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P08AtanMagnitude = N3.frac (44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (44887964514020923323169 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (44887964514020923323169 : Int) = (30803548413650000000000 : Int) * 1 * (44887964514020923323169 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082P08AtanMagnitude) = N3.frac (30803548413650000000000) (44887964514020923323169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082P08AtanReduced = N3.frac (30803548413650000000000) (44887964514020923323169) := by simp only [q11EdgeS005G025082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 44887964514020923323169 = (30803548413650000000000 : Int) * 44887964514020923323169 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082P08AtanMagnitude) = q11EdgeS005G025082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082P08AtanIndex_exact : atIdx q11EdgeS005G025082P08AtanReduced = q11EdgeS005G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P08AtanReduced = N3.frac (30803548413650000000000) (44887964514020923323169) := by simp only [q11EdgeS005G025082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (44887964514020923323169 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 44887964514020923323169 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (44887964514020923323169 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 44887964514020923323169 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (44887964514020923323169 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 44887964514020923323169 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082P08AtanIndex]
theorem q11EdgeS005G025082P08AtanRatio_exact : (q11EdgeS005G025082P08AtanReduced - (q11EdgeS005G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P08AtanReduced * ((q11EdgeS005G025082P08AtanIndex : Rat) / 4)) = q11EdgeS005G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P08AtanReduced = N3.frac (30803548413650000000000) (44887964514020923323169) := by simp only [q11EdgeS005G025082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (179551858056083693292676 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 4 - (3 : Int) * 44887964514020923323169) * (179551858056083693292676 : Int) = (-11449699887462769969507 : Int) * 44887964514020923323169 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P08AtanReduced - ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11449699887462769969507) (179551858056083693292676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (3 : Int) * (44887964514020923323169 : Int) = (23102661310237500000000 : Int) * 44887964514020923323169 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P08AtanReduced * ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (23102661310237500000000) (44887964514020923323169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 44887964514020923323169 + (23102661310237500000000 : Int) * 1) * (44887964514020923323169 : Int) = (67990625824258423323169 : Int) * 1 * 44887964514020923323169 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P08AtanReduced * ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (67990625824258423323169) (44887964514020923323169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (179551858056083693292676 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44887964514020923323169 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (271962503297033693292676 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67990625824258423323169 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11449699887462769969507 : Int) * 44887964514020923323169 * (271962503297033693292676 : Int) = (-11449699887462769969507 : Int) * 179551858056083693292676 * (67990625824258423323169 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P08AtanReduced - ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P08AtanReduced * ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11449699887462769969507) (271962503297033693292676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P08AtanRatio = N3.frac (-11449699887462769969507) (271962503297033693292676) := by simp only [q11EdgeS005G025082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (271962503297033693292676 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (271962503297033693292676 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-11449699887462769969507 : Int) * 271962503297033693292676 = (-11449699887462769969507 : Int) * 271962503297033693292676 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P08AtanReduced - ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P08AtanReduced * ((q11EdgeS005G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P08AtanDown_exact : rdn q11EdgeS005G025082P08AtanRatio = q11EdgeS005G025082P08AtanDown := by
  have hBridge1 : q11EdgeS005G025082P08AtanRatio = N3.frac (-11449699887462769969507) (271962503297033693292676) := by simp only [q11EdgeS005G025082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (271962503297033693292676 : Nat) := by decide +kernel
  have hInt3 : (-46289756890 : Int) * 271962503297033693292676 ≤ (-11449699887462769969507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11449699887462769969507 : Int) * 1099511627776 < ((-46289756890 : Int)+1) * 271962503297033693292676 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P08AtanRatio) = N3.frac (-46289756890) 1099511627776 := root129_rdn_cert (-46289756890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-46289756890 : Int) * 549755813888 = (-23144878445 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P08AtanRatio) = q11EdgeS005G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P08AtanUp_exact : rup q11EdgeS005G025082P08AtanRatio = q11EdgeS005G025082P08AtanUp := by
  have hBridge1 : q11EdgeS005G025082P08AtanRatio = N3.frac (-11449699887462769969507) (271962503297033693292676) := by simp only [q11EdgeS005G025082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (271962503297033693292676 : Nat) := by decide +kernel
  have hInt3 : ((-46289756889 : Int)-1) * 271962503297033693292676 < (-11449699887462769969507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11449699887462769969507 : Int) * 1099511627776 ≤ (-46289756889 : Int) * 271962503297033693292676 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P08AtanRatio) = N3.frac (-46289756889) 1099511627776 := root129_rup_cert (-46289756889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P08AtanUp = N3.frac (-46289756889) (1099511627776) := by simp only [q11EdgeS005G025082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-46289756889 : Int) * 1099511627776 = (-46289756889 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P08AtanRatio) = q11EdgeS005G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P08AtanH0 : Rat := ((1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G025082P08AtanH1 : Rat := ((1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G025082P08AtanH2 : Rat := ((19107453089040612212754097360172624768075101001075328620243302634221908637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G025082P08AtanH3 : Rat := ((9030593084141780534360272690664701885289041217839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G025082P08AtanH4 : Rat := ((3319724835356125799879759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P08AtanP1 : Rat := ((535685398233825618025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G025082P08AtanP2 : Rat := ((286958845880932342563310617544773204900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G025082P08AtanP3 : Rat := ((153719663632446232022949118920174734924377856318098599333765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G025082P08AtanP4 : Rat := ((82345379229316680866265700547851756822148929898830666679554829648948350516125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G025082P08AtanP5 : Rat := ((44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G025082P08AtanP6 : Rat := ((23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G025082P08AtanH6_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 6 0 = q11EdgeS005G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P08AtanH5_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 5 1 = q11EdgeS005G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-535685398233825618025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH6)) = q11EdgeS005G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 5 0 q11EdgeS005G025082P08AtanH6 q11EdgeS005G025082P08AtanH5 q11EdgeS005G025082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5dfcd885bc1a145a : q11EdgeS005G025082P08AtanH4 = N3.frac (3319724835356125799879759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanH4_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 4 2 = q11EdgeS005G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH4 = N3.frac (3319724835356125799879759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5dfcd885bc1a145a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-535685398233825618025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-535685398233825618025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH5) = N3.frac (-535685398233825618025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-535685398233825618025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319724835356125799879759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH5)) = N3.frac (3319724835356125799879759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319724835356125799879759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319724835356125799879759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH5)) = q11EdgeS005G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 4 1 q11EdgeS005G025082P08AtanH5 q11EdgeS005G025082P08AtanH4 q11EdgeS005G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0ae71d510e75139 : q11EdgeS005G025082P08AtanH3 = N3.frac (9030593084141780534360272690664701885289041217839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanH3_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 3 3 = q11EdgeS005G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH3 = N3.frac (9030593084141780534360272690664701885289041217839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0ae71d510e75139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH4 = N3.frac (3319724835356125799879759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5dfcd885bc1a145a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-535685398233825618025 : Int) * (3319724835356125799879759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1778328120454467432146744538185614118863055975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH4) = N3.frac (-1778328120454467432146744538185614118863055975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1778328120454467432146744538185614118863055975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030593084141780534360272690664701885289041217839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH4)) = N3.frac (9030593084141780534360272690664701885289041217839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030593084141780534360272690664701885289041217839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030593084141780534360272690664701885289041217839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH4)) = q11EdgeS005G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 3 2 q11EdgeS005G025082P08AtanH4 q11EdgeS005G025082P08AtanH3 q11EdgeS005G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_445bf08640000178 : q11EdgeS005G025082P08AtanH2 = N3.frac (19107453089040612212754097360172624768075101001075328620243302634221908637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanH2_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 2 4 = q11EdgeS005G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH2 = N3.frac (19107453089040612212754097360172624768075101001075328620243302634221908637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_445bf08640000178
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH3 = N3.frac (9030593084141780534360272690664701885289041217839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0ae71d510e75139
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535685398233825618025 : Int) * (9030593084141780534360272690664701885289041217839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4837556852566121203009178011857957223874613956196582133442902829947975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH3) = N3.frac (-4837556852566121203009178011857957223874613956196582133442902829947975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4837556852566121203009178011857957223874613956196582133442902829947975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19107453089040612212754097360172624768075101001075328620243302634221908637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH3)) = N3.frac (19107453089040612212754097360172624768075101001075328620243302634221908637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19107453089040612212754097360172624768075101001075328620243302634221908637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19107453089040612212754097360172624768075101001075328620243302634221908637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH3)) = q11EdgeS005G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 2 3 q11EdgeS005G025082P08AtanH3 q11EdgeS005G025082P08AtanH2 q11EdgeS005G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8743b3b938bc0e95 : q11EdgeS005G025082P08AtanH1 = N3.frac (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanH1_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 1 5 = q11EdgeS005G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH1 = N3.frac (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8743b3b938bc0e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH2 = N3.frac (19107453089040612212754097360172624768075101001075328620243302634221908637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_445bf08640000178
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535685398233825618025 : Int) * (19107453089040612212754097360172624768075101001075328620243302634221908637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2047116723447372363756291165097282290036870636146563724221311866531194462569006165608322076385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH2) = N3.frac (-2047116723447372363756291165097282290036870636146563724221311866531194462569006165608322076385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2047116723447372363756291165097282290036870636146563724221311866531194462569006165608322076385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH2)) = N3.frac (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH2)) = q11EdgeS005G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 1 4 q11EdgeS005G025082P08AtanH2 q11EdgeS005G025082P08AtanH1 q11EdgeS005G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63ee8cc6de7ba28e : q11EdgeS005G025082P08AtanH0 = N3.frac (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanH0_exact : hsum (-q11EdgeS005G025082P08AtanDown ^ 2) 0 6 = q11EdgeS005G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge8 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (-535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P08AtanH0 = N3.frac (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63ee8cc6de7ba28e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P08AtanH1 = N3.frac (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8743b3b938bc0e95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-535685398233825618025 : Int) * (1925347435220811334797376576511334508620997288209114334157679513941799886222305865144173873557791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1031380507574735091717198783445273443913194853387034500728106749804665401034673596124296460295925709548526686128782775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH1) = N3.frac (-1031380507574735091717198783445273443913194853387034500728106749804665401034673596124296460295925709548526686128782775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1031380507574735091717198783445273443913194853387034500728106749804665401034673596124296460295925709548526686128782775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH1)) = N3.frac (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P08AtanDown ^ 2)) * q11EdgeS005G025082P08AtanH1)) = q11EdgeS005G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P08AtanDown ^ 2) 0 5 q11EdgeS005G025082P08AtanH1 q11EdgeS005G025082P08AtanH0 q11EdgeS005G025082P08AtanH1_exact hBridge33
theorem q11EdgeS005G025082P08AtanP0_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ba8ef7c44be9788 : q11EdgeS005G025082P08AtanP1 = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP1_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP1 = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ba8ef7c44be9788
  have hBridge2 : q11EdgeS005G025082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP0 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535685398233825618025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (535685398233825618025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP0 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 0 q11EdgeS005G025082P08AtanP0 q11EdgeS005G025082P08AtanP1 q11EdgeS005G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_341996f025e5347a : q11EdgeS005G025082P08AtanP2 = N3.frac (286958845880932342563310617544773204900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP2_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP2 = N3.frac (286958845880932342563310617544773204900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_341996f025e5347a
  have hBridge2 : q11EdgeS005G025082P08AtanP1 = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ba8ef7c44be9788
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535685398233825618025 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (286958845880932342563310617544773204900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP1 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (286958845880932342563310617544773204900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286958845880932342563310617544773204900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (286958845880932342563310617544773204900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP1 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 1 q11EdgeS005G025082P08AtanP1 q11EdgeS005G025082P08AtanP2 q11EdgeS005G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9147d6c640f7f3ad : q11EdgeS005G025082P08AtanP3 = N3.frac (153719663632446232022949118920174734924377856318098599333765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP3_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP3 = N3.frac (153719663632446232022949118920174734924377856318098599333765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9147d6c640f7f3ad
  have hBridge2 : q11EdgeS005G025082P08AtanP2 = N3.frac (286958845880932342563310617544773204900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_341996f025e5347a
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286958845880932342563310617544773204900625 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (153719663632446232022949118920174734924377856318098599333765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP2 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (153719663632446232022949118920174734924377856318098599333765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153719663632446232022949118920174734924377856318098599333765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (153719663632446232022949118920174734924377856318098599333765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP2 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 2 q11EdgeS005G025082P08AtanP2 q11EdgeS005G025082P08AtanP3 q11EdgeS005G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a485a87291fa9aed : q11EdgeS005G025082P08AtanP4 = N3.frac (82345379229316680866265700547851756822148929898830666679554829648948350516125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP4_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP4 = N3.frac (82345379229316680866265700547851756822148929898830666679554829648948350516125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a485a87291fa9aed
  have hBridge2 : q11EdgeS005G025082P08AtanP3 = N3.frac (153719663632446232022949118920174734924377856318098599333765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9147d6c640f7f3ad
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153719663632446232022949118920174734924377856318098599333765625 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (82345379229316680866265700547851756822148929898830666679554829648948350516125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP3 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (82345379229316680866265700547851756822148929898830666679554829648948350516125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82345379229316680866265700547851756822148929898830666679554829648948350516125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (82345379229316680866265700547851756822148929898830666679554829648948350516125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP3 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 3 q11EdgeS005G025082P08AtanP3 q11EdgeS005G025082P08AtanP4 q11EdgeS005G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb56b841e826c5b6 : q11EdgeS005G025082P08AtanP5 = N3.frac (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP5_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP5 = N3.frac (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb56b841e826c5b6
  have hBridge2 : q11EdgeS005G025082P08AtanP4 = N3.frac (82345379229316680866265700547851756822148929898830666679554829648948350516125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a485a87291fa9aed
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82345379229316680866265700547851756822148929898830666679554829648948350516125390625 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP4 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP4 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 4 q11EdgeS005G025082P08AtanP4 q11EdgeS005G025082P08AtanP5 q11EdgeS005G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ceff53eab1814bd7 : q11EdgeS005G025082P08AtanP6 = N3.frac (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanP6_exact : (q11EdgeS005G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P08AtanP6 = N3.frac (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceff53eab1814bd7
  have hBridge2 : q11EdgeS005G025082P08AtanP5 = N3.frac (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb56b841e826c5b6
  have hBridge3 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23144878445 : Int) * (-23144878445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (535685398233825618025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P08AtanDown ^ 2) = (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanDown) := pow_two q11EdgeS005G025082P08AtanDown
  have hBridge10 : (q11EdgeS005G025082P08AtanDown ^ 2) = N3.frac (535685398233825618025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44111217265171898647682497673721056202733082853150188957029148744488780102213077145595940941285166015625 : Int) * (535685398233825618025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P08AtanP5 * (q11EdgeS005G025082P08AtanDown ^ 2)) = N3.frac (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P08AtanP5 * (q11EdgeS005G025082P08AtanDown ^ 2)) = q11EdgeS005G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P08AtanDown ^ 2) 5 q11EdgeS005G025082P08AtanP5 q11EdgeS005G025082P08AtanP6 q11EdgeS005G025082P08AtanP5_exact hBridge19
def q11EdgeS005G025082P08AtanSeries : QI := ⟨((-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685 : Rat) / (693 * 2 ^ 507)), ((-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS005G025082P08AtanShifted : QI := ⟨((83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879 : Rat) / (330448150634765625 * 2 ^ 507)), ((83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G025082P08AtanPositive : QI := ⟨((134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Rat) / (330448150634765625 * 2 ^ 507)), ((134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G025082P08AtanValue : QI := ⟨((-532917155997 : Rat) / 549755813888), ((-133229288999 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_99d0ce4d0dd2648a : q11EdgeS005G025082P08AtanSeries.lo = N3.frac (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a08035c9009ae6a5 : q11EdgeS005G025082P08AtanSeries.hi = N3.frac (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanSeries_exact : atser q11EdgeS005G025082P08AtanRatio = q11EdgeS005G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P08AtanRatio q11EdgeS005G025082P08AtanDown q11EdgeS005G025082P08AtanUp q11EdgeS005G025082P08AtanH0 q11EdgeS005G025082P08AtanP6 q11EdgeS005G025082P08AtanSeries
    q11EdgeS005G025082P08AtanDown_exact q11EdgeS005G025082P08AtanUp_exact q11EdgeS005G025082P08AtanH0_exact q11EdgeS005G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08AtanDown = N3.frac (-23144878445) (549755813888) := by simp only [q11EdgeS005G025082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P08AtanUp = N3.frac (-46289756889) (1099511627776) := by simp only [q11EdgeS005G025082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P08AtanH0 = N3.frac (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63ee8cc6de7ba28e
  have hBridge7 : q11EdgeS005G025082P08AtanP6 = N3.frac (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceff53eab1814bd7
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-23144878445 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-23144878445 : Int) * (1746526398314913206931282787738124286038983401270296456116114602315301586608409611441321240476359852791507037939959120457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-40423141189982319005149671590119623092674681353773670065921749276277170785567280271579061361021962688937524321482357051246377849365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) = N3.frac (-40423141189982319005149671590119623092674681353773670065921749276277170785567280271579061361021962688937524321482357051246377849365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082P08AtanDown) = N3.frac (23144878445) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23144878445) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23144878445 : Int) * (23629734987272412704363330053138359885474890944016557317472737693815543348708234731621561004122812586103556525118242431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (546907343967983614144362995195302730315980471998894519180281788524730379057480340633908227181574641156882911956048310332363487548828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) = N3.frac (546907343967983614144362995195302730315980471998894519180281788524730379057480340633908227181574641156882911956048310332363487548828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (546907343967983614144362995195302730315980471998894519180281788524730379057480340633908227181574641156882911956048310332363487548828125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (42069795689844893395720230399638671562767728615299578398483214501902336850575410817992940552428818550529454765849870025566422119140625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat)) = N3.frac (42069795689844893395720230399638671562767728615299578398483214501902336850575410817992940552428818550529454765849870025566422119140625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-40423141189982319005149671590119623092674681353773670065921749276277170785567280271579061361021962688937524321482357051246377849365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (42069795689844893395720230399638671562767728615299578398483214501902336850575410817992940552428818550529454765849870025566422119140625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) - (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat))) = N3.frac (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-40423141189982319005149671590119623092674681353773670065921749276277170785567280271579061361021962688937524321482357051246377849365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (42069795689844893395720230399638671562767728615299578398483214501902336850575410817992940552428818550529454765849870025566422119140625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-12217144773624312847708105062533237915983409593960686265340959851843522545283754893640609345186396501579416894472331951325390111654740851283236596101341435 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) + (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat))) = N3.frac (-12217144773624312847708105062533237915983409593960686265340959851843522545283754893640609345186396501579416894472331951325390111654740851283236596101341435) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-46289756889 : Int) * 549755813888 - (-23144878445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082P08AtanUp - q11EdgeS005G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-12217144773624312847708105062533237915983409593960686265340959851843522545283754893640609345186396501579416894472331951325390111654740851283236596101341435 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) + (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P08AtanUp - q11EdgeS005G025082P08AtanDown)) = N3.frac (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082P08AtanSeries.lo = N3.frac (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99d0ce4d0dd2648a
  have hBridge53 : q11EdgeS005G025082P08AtanSeries.hi = N3.frac (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a08035c9009ae6a5
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) - (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat))) = q11EdgeS005G025082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082P08AtanDown * q11EdgeS005G025082P08AtanH0) + (((-q11EdgeS005G025082P08AtanDown) * q11EdgeS005G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P08AtanUp - q11EdgeS005G025082P08AtanDown)) = q11EdgeS005G025082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ec79bbcaa7fabcad : q11EdgeS005G025082P08AtanShifted.lo = N3.frac (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56c0ff831e4db7cc : q11EdgeS005G025082P08AtanShifted.hi = N3.frac (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanShifted_exact : atanS q11EdgeS005G025082P08AtanReduced = q11EdgeS005G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P08AtanReduced q11EdgeS005G025082P08AtanRatio q11EdgeS005G025082P08AtanIndex q11EdgeS005G025082P08AtanSeries q11EdgeS005G025082P08AtanShifted
    q11EdgeS005G025082P08AtanIndex_exact q11EdgeS005G025082P08AtanRatio_exact q11EdgeS005G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P08AtanSeries.lo = N3.frac (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99d0ce4d0dd2648a
  have hBridge9 : q11EdgeS005G025082P08AtanSeries.hi = N3.frac (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a08035c9009ae6a5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-12217144773624312906016841888658260162451648927859885051337031712648738205581490193277248220083915895317632500138674462359214417122660706718297653230247685 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082P08AtanSeries.lo) = N3.frac (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-12217144773360229382697242926748637466734549211894795333594521252289641225334977718957736106081980958436960847595652256102351196900523877754703053411246331 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082P08AtanSeries.hi) = N3.frac (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P08AtanShifted.lo = N3.frac (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec79bbcaa7fabcad
  have hBridge21 : q11EdgeS005G025082P08AtanShifted.hi = N3.frac (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c0ff831e4db7cc
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082P08AtanSeries.lo) = q11EdgeS005G025082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082P08AtanSeries.hi) = q11EdgeS005G025082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5ea9db788d63891c : q11EdgeS005G025082P08AtanPositive.lo = N3.frac (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3b14cbcb0cccf2d : q11EdgeS005G025082P08AtanPositive.hi = N3.frac (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P08AtanPositive_exact : atanP q11EdgeS005G025082P08AtanMagnitude = q11EdgeS005G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P08AtanMagnitude q11EdgeS005G025082P08AtanReduced q11EdgeS005G025082P08AtanShifted q11EdgeS005G025082P08AtanPositive
    q11EdgeS005G025082P08AtanReduced_exact q11EdgeS005G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08AtanMagnitude = N3.frac (44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (44887964514020923323169 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082P08AtanShifted.lo = N3.frac (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec79bbcaa7fabcad
  have hBridge24 : q11EdgeS005G025082P08AtanShifted.hi = N3.frac (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c0ff831e4db7cc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (83270866885042952076712329167494656706592770123105329114674008224305641968649713013169319624960305412560009078944564778956540772768377852459364307556917157377406890907081 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P08AtanShifted.hi) = N3.frac (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (83270866884917027239785887115420013540930600812138606114652676686862814267399236961917378150866765607816701372677828172066446267147904030102951321114519290219755726989879 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P08AtanShifted.lo) = N3.frac (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082P08AtanPositive.lo = N3.frac (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ea9db788d63891c
  have hBridge46 : q11EdgeS005G025082P08AtanPositive.hi = N3.frac (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b14cbcb0cccf2d
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P08AtanShifted.hi) = q11EdgeS005G025082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P08AtanShifted.lo) = q11EdgeS005G025082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082P08AtanValue_exact : atanI q11EdgeS005G025082P08AtanArgument = q11EdgeS005G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P08AtanArgument q11EdgeS005G025082P08AtanMagnitude q11EdgeS005G025082P08AtanPositive q11EdgeS005G025082P08AtanValue
    q11EdgeS005G025082P08AtanMagnitude_exact q11EdgeS005G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08AtanArgument = N3.frac (-44887964514020923323169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-44887964514020923323169 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P08AtanPositive.lo = N3.frac (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ea9db788d63891c
  have hBridge10 : q11EdgeS005G025082P08AtanPositive.hi = N3.frac (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b14cbcb0cccf2d
  have hBridge11 : (-q11EdgeS005G025082P08AtanPositive.hi) = N3.frac (-134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841) (((330448150634765625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1065834311994 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (-134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71386753123390319530677066978510668396208476597474252140970502205282240625529343129527961855278362920850210840554669695006281858391634469732450171513881054897715632144384 rfl
  have hInt14 : (-134214982146600559618374922378192322248177017116034528649034050017939451366106613797233680303248052170776253073050305004669394147543681260484571850076601952911709412496841 : Int) * 1099511627776 < ((-1065834311994 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67069038580224567915559533357275843596353348226002548341934827268022246734604901654047854427793632984030433208541956843652626758936159560172131714438118945102284367855615 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P08AtanPositive.hi)) = N3.frac (-1065834311994) 1099511627776 := root129_rdn_cert (-1065834311994 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P08AtanPositive.lo) = N3.frac (-134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879) (((330448150634765625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-1065834311992 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (-134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71386784607363850092451136771482725010125465626784759194683054863851015426815099381957133430719241932296090532515485168675924071716229225022747930639730963200320676560895 rfl
  have hInt19 : (-134214982146474634780756201367599604645283664803388873089049909356379239662441611098615216392353841142115066285368208418254896421677724305434864320547565115604535339149879 : Int) * 1099511627776 ≤ (-1065834311992 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67069007096251037353785463564303786982436359196692041288222274609453471933319145401618682852352753972584553516581141369982984545611564804881833955312269036799679323439104 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P08AtanPositive.lo)) = N3.frac (-1065834311992) 1099511627776 := root129_rup_cert (-1065834311992 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P08AtanValue.lo = N3.frac (-532917155997) (549755813888) := by simp only [q11EdgeS005G025082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P08AtanValue.hi = N3.frac (-133229288999) (137438953472) := by simp only [q11EdgeS005G025082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1065834311994 : Int) * 549755813888 = (-532917155997 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P08AtanPositive.hi)) = q11EdgeS005G025082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1065834311992 : Int) * 137438953472 = (-133229288999 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P08AtanPositive.lo)) = q11EdgeS005G025082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P08 : EV := ⟨⟨((16720383085 : Rat) / 274877906944), ((8360191543 : Rat) / 137438953472)⟩, ⟨((613468055065 : Rat) / 2199023255552), ((613468055067 : Rat) / 2199023255552)⟩, ⟨((-532917155997 : Rat) / 549755813888), ((-133229288999 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G025082P08AtU_exact : edge q11EdgeS005G025082P08U q11EdgeS005G025082Y = q11EdgeS005G025082P08 := by
  refine q11Edge082_exact q11EdgeS005G025082P08U q11EdgeS005G025082Y q11EdgeS005G025082P08LogArgument q11EdgeS005G025082P08AtanArgument q11EdgeS005G025082P08LogValue q11EdgeS005G025082P08AtanValue q11EdgeS005G025082P08
    q11EdgeS005G025082P08LogArgument_exact q11EdgeS005G025082P08AtanArgument_exact q11EdgeS005G025082P08LogValue_exact q11EdgeS005G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P08U = N3.frac (-44887964514020923323169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-44887964514020923323169 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P08LogValue.lo = N3.frac (613468055065) (1099511627776) := by simp only [q11EdgeS005G025082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P08LogValue.hi = N3.frac (613468055067) (1099511627776) := by simp only [q11EdgeS005G025082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (613468055065 : Int) * (2199023255552 : Int) = (613468055065 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) = N3.frac (613468055065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (613468055067 : Int) * (2199023255552 : Int) = (613468055067 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) = N3.frac (613468055067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P08AtanValue.lo = N3.frac (-532917155997) (549755813888) := by simp only [q11EdgeS005G025082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P08AtanValue.hi = N3.frac (-133229288999) (137438953472) := by simp only [q11EdgeS005G025082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((613468055067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1585555200485 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1585555200485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-44887964514020923323169 : Int) * (-1585555200485 : Int) * (18114525373010449415220691468288000 : Int) = (14234469114878402134630407248107393 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (14234469114878402134630407248107393) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-532917155997 : Int) * (35379932369161034014102913024 : Int) = (-25649592836278529584623515625 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.lo) = N3.frac (-25649592836278529584623515625) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((14234469114878402134630407248107393 : Int) * 35379932369161034014102913024 + (-25649592836278529584623515625 : Int) * 18114525373010449415220691468288000) * (18114525373010449415220691468288000 : Int) = (1101877582703794987303167248107393 : Int) * 18114525373010449415220691468288000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.lo)) = N3.frac (1101877582703794987303167248107393) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((613468055065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1585555200487 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1585555200487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-44887964514020923323169 : Int) * (-1585555200487 : Int) * (90572626865052247076103457341440000 : Int) = (71172345574481786602180078087183303 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (71172345574481786602180078087183303) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-133229288999 : Int) * (8844983092290258503525728256 : Int) = (-6412398209057599760056796875 : Int) * 8237532425942140169 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.hi) = N3.frac (-6412398209057599760056796875) (8844983092290258503525728256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((71172345574481786602180078087183303 : Int) * 8844983092290258503525728256 + (-6412398209057599760056796875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (5509387913731965059198478087183303 : Int) * 90572626865052247076103457341440000 * 8844983092290258503525728256 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.hi)) = N3.frac (5509387913731965059198478087183303) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18114525373010449415220691468288000 : Nat) := by decide +kernel
  have hInt79 : (66881532340 : Int) * 18114525373010449415220691468288000 ≤ (1101877582703794987303167248107393 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1101877582703794987303167248107393 : Int) * 1099511627776 < ((66881532340 : Int)+1) * 18114525373010449415220691468288000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.lo))) = N3.frac (66881532340) 1099511627776 := root129_rdn_cert (66881532340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((66881532344 : Int)-1) * 90572626865052247076103457341440000 < (5509387913731965059198478087183303 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5509387913731965059198478087183303 : Int) * 1099511627776 ≤ (66881532344 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.hi))) = N3.frac (66881532344) 1099511627776 := root129_rup_cert (66881532344 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P08.g.lo = N3.frac (16720383085) (274877906944) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66881532340 : Int) * 274877906944 = (16720383085 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.lo))) = q11EdgeS005G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P08.g.hi = N3.frac (8360191543) (137438953472) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (66881532344 : Int) * 137438953472 = (8360191543 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P08AtanValue.hi))) = q11EdgeS005G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P08.l.lo = N3.frac (613468055065) (2199023255552) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (613468055065 : Int) * 2199023255552 = (613468055065 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.lo) = q11EdgeS005G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P08.l.hi = N3.frac (613468055067) (2199023255552) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (613468055067 : Int) * 2199023255552 = (613468055067 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P08LogValue.hi) = q11EdgeS005G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P08.a.lo = N3.frac (-532917155997) (549755813888) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-532917155997 : Int) * 549755813888 = (-532917155997 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P08AtanValue.lo = q11EdgeS005G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P08.a.hi = N3.frac (-133229288999) (137438953472) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-133229288999 : Int) * 137438953472 = (-133229288999 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P08AtanValue.hi = q11EdgeS005G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P08_exact : edge (q11EdgeS005G025082X - pinnedEdge 8) q11EdgeS005G025082Y = q11EdgeS005G025082P08 := by
  rw [q11EdgeS005G025082P08U_exact]
  exact q11EdgeS005G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
