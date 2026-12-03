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

def q11EdgeS005G025082P07U : Rat := ((-4967438343475885714693 : Rat) / 5148457766213837605625)
def q11EdgeS005G025082P07LogArgument : Rat := ((39501359241110692658616689623346867396084249 : Rat) / 26506617370487578518731479589079433031640625)
def q11EdgeS005G025082P07AtanArgument : Rat := ((-21691870495527885217 : Rat) / 16814163981250000000)
theorem q11EdgeS005G025082P07U_exact : q11EdgeS005G025082X - pinnedEdge 7 = q11EdgeS005G025082P07U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (36 : Int) * 41187662129710700845000) * (5148457766213837605625 : Int) = (-4967438343475885714693 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 7) = N3.frac (-4967438343475885714693) (5148457766213837605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P07U = N3.frac (-4967438343475885714693) (5148457766213837605625) := by simp only [q11EdgeS005G025082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4967438343475885714693 : Int) * 5148457766213837605625 = (-4967438343475885714693 : Int) * 5148457766213837605625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 7) = q11EdgeS005G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P07LogArgument_exact : q11EdgeS005G025082P07U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P07LogArgument := by
  have hBridge1 : q11EdgeS005G025082P07U = N3.frac (-4967438343475885714693) (5148457766213837605625) := by simp only [q11EdgeS005G025082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4967438343475885714693 : Int) * (-4967438343475885714693 : Int) * (26506617370487578518731479589079433031640625 : Int) = (24675443696234451541330400560846867396084249 : Int) * 5148457766213837605625 * 5148457766213837605625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07U * q11EdgeS005G025082P07U) = N3.frac (24675443696234451541330400560846867396084249) (26506617370487578518731479589079433031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07U ^ 2) = (q11EdgeS005G025082P07U * q11EdgeS005G025082P07U) := pow_two q11EdgeS005G025082P07U
  have hBridge8 : (q11EdgeS005G025082P07U ^ 2) = N3.frac (24675443696234451541330400560846867396084249) (26506617370487578518731479589079433031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((24675443696234451541330400560846867396084249 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 26506617370487578518731479589079433031640625) * (26506617370487578518731479589079433031640625 : Int) = (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P07U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P07LogArgument = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := by simp only [q11EdgeS005G025082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 = (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P07U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P07AtanArgument_exact : q11EdgeS005G025082P07U / q11EdgeS005G025082Y = q11EdgeS005G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P07U = N3.frac (-4967438343475885714693) (5148457766213837605625) := by simp only [q11EdgeS005G025082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4967438343475885714693 : Int) * 8237532425942140169 * (16814163981250000000 : Int) = (-21691870495527885217 : Int) * 5148457766213837605625 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07U / q11EdgeS005G025082Y) = N3.frac (-21691870495527885217) (16814163981250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P07AtanArgument = N3.frac (-21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-21691870495527885217 : Int) * 16814163981250000000 = (-21691870495527885217 : Int) * 16814163981250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P07U / q11EdgeS005G025082Y) = q11EdgeS005G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P07LogK : Int := 1
def q11EdgeS005G025082P07LogDown : Rat := ((819270961501 : Rat) / 1099511627776)
def q11EdgeS005G025082P07LogUp : Rat := ((409635480751 : Rat) / 549755813888)
def q11EdgeS005G025082P07LogY : Rat := ((-280240666275 : Rat) / 1918782589277)
theorem q11EdgeS005G025082P07LogK_exact : logRed q11EdgeS005G025082P07LogArgument = q11EdgeS005G025082P07LogK := by
  have hBridge1 : q11EdgeS005G025082P07LogArgument = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := by simp only [q11EdgeS005G025082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (26506617370487578518731479589079433031640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10996669099444355061867802097190262342181374 : Int) * 39501359241110692658616689623346867396084249 + (-16387733315093398754252382599457157694312029 : Int) * 26506617370487578518731479589079433031640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P07LogArgument.num = (39501359241110692658616689623346867396084249 : Int) ∧ q11EdgeS005G025082P07LogArgument.den = (26506617370487578518731479589079433031640625 : Nat) := N3.canonical hInt2 (10996669099444355061867802097190262342181374) (-16387733315093398754252382599457157694312029) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39501359241110692658616689623346867396084249 := by decide +kernel
  have hInt6 : (39501359241110692658616689623346867396084249 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 39501359241110692658616689623346867396084249 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26506617370487578518731479589079433031640625 := by decide +kernel
  have hInt9 : (26506617370487578518731479589079433031640625 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 26506617370487578518731479589079433031640625 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39501359241110692658616689623346867396084249 : Int) * 1 * (26506617370487578518731479589079433031640625 : Int) = (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P07LogArgument / pow2z (0 : Int)) = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (26506617370487578518731479589079433031640625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 26506617370487578518731479589079433031640625 < (39501359241110692658616689623346867396084249 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G025082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39501359241110692658616689623346867396084249 : Int) - (Nat.log2 26506617370487578518731479589079433031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G025082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G025082P07LogDown_exact : rdn (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK) = q11EdgeS005G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogArgument = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := by simp only [q11EdgeS005G025082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53013234740975157037462959178158866063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39501359241110692658616689623346867396084249 : Int) * 1 * (53013234740975157037462959178158866063281250 : Int) = (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK) = N3.frac (39501359241110692658616689623346867396084249) (53013234740975157037462959178158866063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53013234740975157037462959178158866063281250 : Nat) := by decide +kernel
  have hInt17 : (819270961501 : Int) * 53013234740975157037462959178158866063281250 ≤ (39501359241110692658616689623346867396084249 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (39501359241110692658616689623346867396084249 : Int) * 1099511627776 < ((819270961501 : Int)+1) * 53013234740975157037462959178158866063281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK)) = N3.frac (819270961501) 1099511627776 := root129_rdn_cert (819270961501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P07LogDown = N3.frac (819270961501) (1099511627776) := by simp only [q11EdgeS005G025082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (819270961501 : Int) * 1099511627776 = (819270961501 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK)) = q11EdgeS005G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P07LogUp_exact : rup (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK) = q11EdgeS005G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogArgument = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := by simp only [q11EdgeS005G025082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26506617370487578518731479589079433031640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53013234740975157037462959178158866063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39501359241110692658616689623346867396084249 : Int) * 1 * (53013234740975157037462959178158866063281250 : Int) = (39501359241110692658616689623346867396084249 : Int) * 26506617370487578518731479589079433031640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK) = N3.frac (39501359241110692658616689623346867396084249) (53013234740975157037462959178158866063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53013234740975157037462959178158866063281250 : Nat) := by decide +kernel
  have hInt17 : ((819270961502 : Int)-1) * 53013234740975157037462959178158866063281250 < (39501359241110692658616689623346867396084249 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (39501359241110692658616689623346867396084249 : Int) * 1099511627776 ≤ (819270961502 : Int) * 53013234740975157037462959178158866063281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK)) = N3.frac (819270961502) 1099511627776 := root129_rup_cert (819270961502 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P07LogUp = N3.frac (409635480751) (549755813888) := by simp only [q11EdgeS005G025082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (819270961502 : Int) * 549755813888 = (409635480751 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P07LogArgument / pow2z q11EdgeS005G025082P07LogK)) = q11EdgeS005G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P07LogY_exact : logCoordinate q11EdgeS005G025082P07LogDown = q11EdgeS005G025082P07LogY := by
  have hBridge1 : q11EdgeS005G025082P07LogDown = N3.frac (819270961501) (1099511627776) := by simp only [q11EdgeS005G025082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((819270961501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280240666275 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P07LogDown - (1 : Rat)) = N3.frac (-280240666275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((819270961501 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918782589277 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P07LogDown + (1 : Rat)) = N3.frac (1918782589277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-280240666275 : Int) * 1099511627776 * (1918782589277 : Int) = (-280240666275 : Int) * 1099511627776 * (1918782589277 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P07LogDown - (1 : Rat)) / (q11EdgeS005G025082P07LogDown + (1 : Rat))) = N3.frac (-280240666275) (1918782589277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P07LogDown = ((q11EdgeS005G025082P07LogDown - (1 : Rat)) / (q11EdgeS005G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P07LogDown = N3.frac (-280240666275) (1918782589277) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-280240666275 : Int) * 1918782589277 = (-280240666275 : Int) * 1918782589277 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P07LogDown = q11EdgeS005G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P07LogH0 : Rat := ((52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348 : Rat) / 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973)
def q11EdgeS005G025082P07LogH1 : Rat := ((14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037 : Rat) / 42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111)
def q11EdgeS005G025082P07LogH2 : Rat := ((3902316893856370583941827383125065407245619556817336433476746939617008946528 : Rat) / 19213891948641151343113607624300601007053035701897426512129394733443245498265)
def q11EdgeS005G025082P07LogH3 : Rat := ((151623180043948540207468669329917577559473140869351 : Rat) / 1043743542425425796712230443591939406990673424532957)
def q11EdgeS005G025082P07LogH4 : Rat := ((41205806353346336530590644 : Rat) / 364490935866342299062890171)
def q11EdgeS005G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P07LogP1 : Rat := ((78534831034255922375625 : Rat) / 3681726624912548475382729)
def q11EdgeS005G025082P07LogP2 : Rat := ((6167719685579127150211124006554845543594140625 : Rat) / 13555110940589945411847148618077135155723031487441)
def q11EdgeS005G025082P07LogP3 : Rat := ((484380823373610814653155049556201870296192699200181713219580322265625 : Rat) / 49906212853613380111983396426754807810527365459473835096439986320631806489)
def q11EdgeS005G025082P07LogP4 : Rat := ((38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625 : Rat) / 183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481)
def q11EdgeS005G025082P07LogP5 : Rat := ((2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625 : Rat) / 676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649)
def q11EdgeS005G025082P07LogP6 : Rat := ((234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625 : Rat) / 2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121)
theorem q11EdgeS005G025082P07LogH6_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 6 0 = q11EdgeS005G025082P07LogH6 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P07LogH5_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 5 1 = q11EdgeS005G025082P07LogH5 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681726624912548475382729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH6)) = q11EdgeS005G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 5 0 q11EdgeS005G025082P07LogH6 q11EdgeS005G025082P07LogH5 q11EdgeS005G025082P07LogH6_exact hBridge32
theorem q11EdgeS005G025082P07LogH4_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 4 2 = q11EdgeS005G025082P07LogH4 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH4 = N3.frac (41205806353346336530590644) (364490935866342299062890171) := by simp only [q11EdgeS005G025082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40498992874038033229210019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (1 : Int) * (40498992874038033229210019 : Int) = (78534831034255922375625 : Int) * 3681726624912548475382729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH5) = N3.frac (78534831034255922375625) (40498992874038033229210019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40498992874038033229210019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (364490935866342299062890171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40498992874038033229210019 + (78534831034255922375625 : Int) * 9) * (364490935866342299062890171 : Int) = (41205806353346336530590644 : Int) * 9 * 40498992874038033229210019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH5)) = N3.frac (41205806353346336530590644) (364490935866342299062890171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364490935866342299062890171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (364490935866342299062890171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41205806353346336530590644 : Int) * 364490935866342299062890171 = (41205806353346336530590644 : Int) * 364490935866342299062890171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH5)) = q11EdgeS005G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 4 1 q11EdgeS005G025082P07LogH5 q11EdgeS005G025082P07LogH4 q11EdgeS005G025082P07LogH5_exact hBridge32
theorem q11EdgeS005G025082P07LogH3_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 3 3 = q11EdgeS005G025082P07LogH3 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH3 = N3.frac (151623180043948540207468669329917577559473140869351) (1043743542425425796712230443591939406990673424532957) := by simp only [q11EdgeS005G025082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH4 = N3.frac (41205806353346336530590644) (364490935866342299062890171) := by simp only [q11EdgeS005G025082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (364490935866342299062890171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149106220346489399530318634798848486712953346361851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (41205806353346336530590644 : Int) * (149106220346489399530318634798848486712953346361851 : Int) = (359565671065591525307147790152727263788542072500 : Int) * 3681726624912548475382729 * 364490935866342299062890171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH4) = N3.frac (359565671065591525307147790152727263788542072500) (149106220346489399530318634798848486712953346361851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149106220346489399530318634798848486712953346361851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1043743542425425796712230443591939406990673424532957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149106220346489399530318634798848486712953346361851 + (359565671065591525307147790152727263788542072500 : Int) * 7) * (1043743542425425796712230443591939406990673424532957 : Int) = (151623180043948540207468669329917577559473140869351 : Int) * 7 * 149106220346489399530318634798848486712953346361851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH4)) = N3.frac (151623180043948540207468669329917577559473140869351) (1043743542425425796712230443591939406990673424532957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043743542425425796712230443591939406990673424532957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1043743542425425796712230443591939406990673424532957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151623180043948540207468669329917577559473140869351 : Int) * 1043743542425425796712230443591939406990673424532957 = (151623180043948540207468669329917577559473140869351 : Int) * 1043743542425425796712230443591939406990673424532957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH4)) = q11EdgeS005G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 3 2 q11EdgeS005G025082P07LogH4 q11EdgeS005G025082P07LogH3 q11EdgeS005G025082P07LogH4_exact hBridge32
theorem q11EdgeS005G025082P07LogH2_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 2 4 = q11EdgeS005G025082P07LogH2 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH2 = N3.frac (3902316893856370583941827383125065407245619556817336433476746939617008946528) (19213891948641151343113607624300601007053035701897426512129394733443245498265) := by simp only [q11EdgeS005G025082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH3 = N3.frac (151623180043948540207468669329917577559473140869351) (1043743542425425796712230443591939406990673424532957) := by simp only [q11EdgeS005G025082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1043743542425425796712230443591939406990673424532957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3842778389728230268622721524860120201410607140379485302425878946688649099653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (151623180043948540207468669329917577559473140869351 : Int) * (3842778389728230268622721524860120201410607140379485302425878946688649099653 : Int) = (11907700825628063063821171652989041167002483287570226210173598585671969375 : Int) * 3681726624912548475382729 * 1043743542425425796712230443591939406990673424532957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH3) = N3.frac (11907700825628063063821171652989041167002483287570226210173598585671969375) (3842778389728230268622721524860120201410607140379485302425878946688649099653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3842778389728230268622721524860120201410607140379485302425878946688649099653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19213891948641151343113607624300601007053035701897426512129394733443245498265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3842778389728230268622721524860120201410607140379485302425878946688649099653 + (11907700825628063063821171652989041167002483287570226210173598585671969375 : Int) * 5) * (19213891948641151343113607624300601007053035701897426512129394733443245498265 : Int) = (3902316893856370583941827383125065407245619556817336433476746939617008946528 : Int) * 5 * 3842778389728230268622721524860120201410607140379485302425878946688649099653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH3)) = N3.frac (3902316893856370583941827383125065407245619556817336433476746939617008946528) (19213891948641151343113607624300601007053035701897426512129394733443245498265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19213891948641151343113607624300601007053035701897426512129394733443245498265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19213891948641151343113607624300601007053035701897426512129394733443245498265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3902316893856370583941827383125065407245619556817336433476746939617008946528 : Int) * 19213891948641151343113607624300601007053035701897426512129394733443245498265 = (3902316893856370583941827383125065407245619556817336433476746939617008946528 : Int) * 19213891948641151343113607624300601007053035701897426512129394733443245498265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH3)) = q11EdgeS005G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 2 3 q11EdgeS005G025082P07LogH3 q11EdgeS005G025082P07LogH2 q11EdgeS005G025082P07LogH3_exact hBridge32
theorem q11EdgeS005G025082P07LogH1_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 1 5 = q11EdgeS005G025082P07LogH1 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH1 = N3.frac (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037) (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111) := by simp only [q11EdgeS005G025082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH2 = N3.frac (3902316893856370583941827383125065407245619556817336433476746939617008946528) (19213891948641151343113607624300601007053035701897426512129394733443245498265) := by simp only [q11EdgeS005G025082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19213891948641151343113607624300601007053035701897426512129394733443245498265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (3902316893856370583941827383125065407245619556817336433476746939617008946528 : Int) * (14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037 : Int) = (61293559580226493336855324109260831117785235001360257329976830895007726428605310861440864871116000 : Int) * 3681726624912548475382729 * 19213891948641151343113607624300601007053035701897426512129394733443245498265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH2) = N3.frac (61293559580226493336855324109260831117785235001360257329976830895007726428605310861440864871116000) (14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037 + (61293559580226493336855324109260831117785235001360257329976830895007726428605310861440864871116000 : Int) * 3) * (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 : Int) = (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037 : Int) * 3 * 14148059511100995065171140575818183141714157529341787840701140798868625692433566520557668160436093037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH2)) = N3.frac (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037) (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037 : Int) * 42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 = (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037 : Int) * 42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH2)) = q11EdgeS005G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 1 4 q11EdgeS005G025082P07LogH2 q11EdgeS005G025082P07LogH1 q11EdgeS005G025082P07LogH2_exact hBridge32
theorem q11EdgeS005G025082P07LogH0_exact : hsum (q11EdgeS005G025082P07LogY ^ 2) 0 6 = q11EdgeS005G025082P07LogH0 := by
  have hBridge1 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge8 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P07LogH0 = N3.frac (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348) (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973) := by simp only [q11EdgeS005G025082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P07LogH1 = N3.frac (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037) (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111) := by simp only [q11EdgeS005G025082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78534831034255922375625 : Int) * (14331940189841674545181706548145965635067513234345868612691071291553648871719382453141990755049441037 : Int) * (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) = (375185500400759219266054605809548596951963597002165908935950731320292662491935696278906063864654657558804927557505801174375 : Int) * 3681726624912548475382729 * 42444178533302985195513421727454549425142472588025363522103422396605877077300699561673004481308279111 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH1) = N3.frac (375185500400759219266054605809548596951963597002165908935950731320292662491935696278906063864654657558804927557505801174375) (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 + (375185500400759219266054605809548596951963597002165908935950731320292662491935696278906063864654657558804927557505801174375 : Int) * 1) * (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) = (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348 : Int) * 1 * 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH1)) = N3.frac (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348) (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348 : Int) * 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 = (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348 : Int) * 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P07LogY ^ 2) * q11EdgeS005G025082P07LogH1)) = q11EdgeS005G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 0 5 q11EdgeS005G025082P07LogH1 q11EdgeS005G025082P07LogH0 q11EdgeS005G025082P07LogH1_exact hBridge32
theorem q11EdgeS005G025082P07LogP0_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P07LogP0 := by
  have hBridge1 : q11EdgeS005G025082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P07LogP1_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P07LogP1 := by
  have hBridge1 : q11EdgeS005G025082P07LogP1 = N3.frac (78534831034255922375625) (3681726624912548475382729) := by simp only [q11EdgeS005G025082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (78534831034255922375625 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP0 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78534831034255922375625 : Int) * 3681726624912548475382729 = (78534831034255922375625 : Int) * 3681726624912548475382729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP0 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 0 q11EdgeS005G025082P07LogP0 q11EdgeS005G025082P07LogP1 q11EdgeS005G025082P07LogP0_exact hBridge19
theorem q11EdgeS005G025082P07LogP2_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P07LogP2 := by
  have hBridge1 : q11EdgeS005G025082P07LogP2 = N3.frac (6167719685579127150211124006554845543594140625) (13555110940589945411847148618077135155723031487441) := by simp only [q11EdgeS005G025082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP1 = N3.frac (78534831034255922375625) (3681726624912548475382729) := by simp only [q11EdgeS005G025082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13555110940589945411847148618077135155723031487441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78534831034255922375625 : Int) * (78534831034255922375625 : Int) * (13555110940589945411847148618077135155723031487441 : Int) = (6167719685579127150211124006554845543594140625 : Int) * 3681726624912548475382729 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP1 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (6167719685579127150211124006554845543594140625) (13555110940589945411847148618077135155723031487441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13555110940589945411847148618077135155723031487441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13555110940589945411847148618077135155723031487441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6167719685579127150211124006554845543594140625 : Int) * 13555110940589945411847148618077135155723031487441 = (6167719685579127150211124006554845543594140625 : Int) * 13555110940589945411847148618077135155723031487441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP1 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 1 q11EdgeS005G025082P07LogP1 q11EdgeS005G025082P07LogP2 q11EdgeS005G025082P07LogP1_exact hBridge19
theorem q11EdgeS005G025082P07LogP3_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P07LogP3 := by
  have hBridge1 : q11EdgeS005G025082P07LogP3 = N3.frac (484380823373610814653155049556201870296192699200181713219580322265625) (49906212853613380111983396426754807810527365459473835096439986320631806489) := by simp only [q11EdgeS005G025082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP2 = N3.frac (6167719685579127150211124006554845543594140625) (13555110940589945411847148618077135155723031487441) := by simp only [q11EdgeS005G025082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (13555110940589945411847148618077135155723031487441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49906212853613380111983396426754807810527365459473835096439986320631806489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6167719685579127150211124006554845543594140625 : Int) * (78534831034255922375625 : Int) * (49906212853613380111983396426754807810527365459473835096439986320631806489 : Int) = (484380823373610814653155049556201870296192699200181713219580322265625 : Int) * 13555110940589945411847148618077135155723031487441 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP2 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (484380823373610814653155049556201870296192699200181713219580322265625) (49906212853613380111983396426754807810527365459473835096439986320631806489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49906212853613380111983396426754807810527365459473835096439986320631806489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49906212853613380111983396426754807810527365459473835096439986320631806489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (484380823373610814653155049556201870296192699200181713219580322265625 : Int) * 49906212853613380111983396426754807810527365459473835096439986320631806489 = (484380823373610814653155049556201870296192699200181713219580322265625 : Int) * 49906212853613380111983396426754807810527365459473835096439986320631806489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP2 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 2 q11EdgeS005G025082P07LogP2 q11EdgeS005G025082P07LogP3 q11EdgeS005G025082P07LogP2_exact hBridge19
theorem q11EdgeS005G025082P07LogP4_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P07LogP4 := by
  have hBridge1 : q11EdgeS005G025082P07LogP4 = N3.frac (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625) (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481) := by simp only [q11EdgeS005G025082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP3 = N3.frac (484380823373610814653155049556201870296192699200181713219580322265625) (49906212853613380111983396426754807810527365459473835096439986320631806489) := by simp only [q11EdgeS005G025082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (49906212853613380111983396426754807810527365459473835096439986320631806489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (484380823373610814653155049556201870296192699200181713219580322265625 : Int) * (78534831034255922375625 : Int) * (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 : Int) = (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625 : Int) * 49906212853613380111983396426754807810527365459473835096439986320631806489 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP3 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625) (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625 : Int) * 183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 = (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625 : Int) * 183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP3 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 3 q11EdgeS005G025082P07LogP3 q11EdgeS005G025082P07LogP4 q11EdgeS005G025082P07LogP3_exact hBridge19
theorem q11EdgeS005G025082P07LogP5_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P07LogP5 := by
  have hBridge1 : q11EdgeS005G025082P07LogP5 = N3.frac (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625) (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649) := by simp only [q11EdgeS005G025082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP4 = N3.frac (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625) (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481) := by simp only [q11EdgeS005G025082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38040766119880287074285591138520437571190164949788927547768476291000964904745971832275390625 : Int) * (78534831034255922375625 : Int) * (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 : Int) = (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625 : Int) * 183741032611701234612612215270366014827456591290153088840274555829462671330306058708541144940728481 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP4 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625) (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625 : Int) * 676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 = (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625 : Int) * 676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP4 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 4 q11EdgeS005G025082P07LogP4 q11EdgeS005G025082P07LogP5 q11EdgeS005G025082P07LogP4_exact hBridge19
theorem q11EdgeS005G025082P07LogP6_exact : (q11EdgeS005G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P07LogP6 := by
  have hBridge1 : q11EdgeS005G025082P07LogP6 = N3.frac (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625) (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121) := by simp only [q11EdgeS005G025082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P07LogP5 = N3.frac (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625) (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649) := by simp only [q11EdgeS005G025082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge10 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge9.trans hBridge8
  have hInt11 : (676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2987525139638445616922427882933168402743042549445096011000650840445741707645068258287461031439187908267974853515625 : Int) * (78534831034255922375625 : Int) * (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 : Int) = (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625 : Int) * 676484251855425288581980969620326209648420378418077951218501233132728186693177275685694423421039349286655128587636545804649 * 3681726624912548475382729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P07LogP5 * (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625) (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625 : Int) * 2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 = (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625 : Int) * 2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P07LogP5 * (q11EdgeS005G025082P07LogY ^ 2)) = q11EdgeS005G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07LogY ^ 2) 5 q11EdgeS005G025082P07LogP5 q11EdgeS005G025082P07LogP6 q11EdgeS005G025082P07LogP5_exact hBridge19
def q11EdgeS005G025082P07LogPositive : QI := ⟨((219319951927 : Rat) / 549755813888), ((438639903919 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P07LogPositive_exact : logPos q11EdgeS005G025082P07LogArgument q11EdgeS005G025082P07LogK = q11EdgeS005G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P07LogArgument q11EdgeS005G025082P07LogK q11EdgeS005G025082P07LogDown q11EdgeS005G025082P07LogUp q11EdgeS005G025082P07LogY q11EdgeS005G025082P07LogH0 q11EdgeS005G025082P07LogP6 q11EdgeS005G025082P07LogPositive
    q11EdgeS005G025082P07LogDown_exact q11EdgeS005G025082P07LogUp_exact q11EdgeS005G025082P07LogY_exact q11EdgeS005G025082P07LogH0_exact q11EdgeS005G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07LogDown = N3.frac (819270961501) (1099511627776) := by simp only [q11EdgeS005G025082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P07LogUp = N3.frac (409635480751) (549755813888) := by simp only [q11EdgeS005G025082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P07LogY = N3.frac (-280240666275) (1918782589277) := by simp only [q11EdgeS005G025082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P07LogH0 = N3.frac (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348) (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973) := by simp only [q11EdgeS005G025082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P07LogP6 = N3.frac (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625) (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121) := by simp only [q11EdgeS005G025082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (819270961501 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918782589277 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-280240666275 : Int) * 1 < (0 : Int) * 1918782589277 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082P07LogY) = N3.frac (280240666275) (1918782589277) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280240666275) (1918782589277))
  have hInt18 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-280240666275 : Int) * (52464472893268506440078589266574666739880332735194168152760545682540363037866585924077376667284684552631249828805519828132348 : Int) * (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) = (-14702678839376243207241752219426948194220146559479506824624001302607685972312115093922980601893998994132581756410438564033532692400163700 : Int) * 1918782589277 * 52089287392867747220812534660765118142928369138192002243824594951220070375374650227798470603420029895072444901248014026957973 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0) = N3.frac (-14702678839376243207241752219426948194220146559479506824624001302607685972312115093922980601893998994132581756410438564033532692400163700) (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14702678839376243207241752219426948194220146559479506824624001302607685972312115093922980601893998994132581756410438564033532692400163700 : Int) * (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) = (-29405357678752486414483504438853896388440293118959013649248002605215371944624230187845961203787997988265163512820877128067065384800327400 : Int) * 1 * 99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) = N3.frac (-29405357678752486414483504438853896388440293118959013649248002605215371944624230187845961203787997988265163512820877128067065384800327400) (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4778977636501006734363508207920349351592154120134765065196565172850735868216222828293204289035018158296979709260981116915566574162227225599229904619856590741517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (280240666275 : Int) * (234624782052097156906376445727071869268835504590481391899537964515077915951220088759738092397912192343316826496415224957525730133056640625 : Int) * (4778977636501006734363508207920349351592154120134765065196565172850735868216222828293204289035018158296979709260981116915566574162227225599229904619856590741517 : Int) = (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 1918782589277 * 2490630081390165356466256951312786889207337992905006728285399461228736538976309632855839156634097804975097476915285432481080590712493640399542507121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) = N3.frac (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875) (4778977636501006734363508207920349351592154120134765065196565172850735868216222828293204289035018158296979709260981116915566574162227225599229904619856590741517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1918782589277 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-280240666275 : Int) * (-280240666275 : Int) * (3681726624912548475382729 : Int) = (78534831034255922375625 : Int) * 1918782589277 * 1918782589277 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) = N3.frac (78534831034255922375625) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082P07LogY ^ 2) = (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogY) := pow_two q11EdgeS005G025082P07LogY
  have hBridge39 : (q11EdgeS005G025082P07LogY ^ 2) = N3.frac (78534831034255922375625) (3681726624912548475382729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3681726624912548475382729 - (78534831034255922375625 : Int) * 1) * (3681726624912548475382729 : Int) = (3603191793878292553007104 : Int) * 1 * 3681726624912548475382729 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2)) = N3.frac (3603191793878292553007104) (3681726624912548475382729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4778977636501006734363508207920349351592154120134765065196565172850735868216222828293204289035018158296979709260981116915566574162227225599229904619856590741517 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3681726624912548475382729 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4677037367861965910935640414648020089527307856170210050822984245516101319082718878423982619492548921974550122500207936724224316717396770087940183116739501883392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3603191793878292553007104 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 3681726624912548475382729 * (4677037367861965910935640414648020089527307856170210050822984245516101319082718878423982619492548921974550122500207936724224316717396770087940183116739501883392 : Int) = (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 4778977636501006734363508207920349351592154120134765065196565172850735868216222828293204289035018158296979709260981116915566574162227225599229904619856590741517 * (3603191793878292553007104 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))) = N3.frac (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875) (4677037367861965910935640414648020089527307856170210050822984245516101319082718878423982619492548921974550122500207936724224316717396770087940183116739501883392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4677037367861965910935640414648020089527307856170210050822984245516101319082718878423982619492548921974550122500207936724224316717396770087940183116739501883392 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * (2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 : Int) = (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 1 * 4677037367861965910935640414648020089527307856170210050822984245516101319082718878423982619492548921974550122500207936724224316717396770087940183116739501883392 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2)))) = N3.frac (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875) (2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((409635480751 : Int) * 1099511627776 - (819270961501 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (819270961501 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (819270961501 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (819270961501 : Int) = (1 : Int) * 1099511627776 * (819270961501 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) / q11EdgeS005G025082P07LogDown) = N3.frac (1) (819270961501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29405357678752486414483504438853896388440293118959013649248002605215371944624230187845961203787997988265163512820877128067065384800327400 : Int) * 2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 - (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521) * (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) = (-52976571747131356301396555582451574150070474856191434983189403249962328221888928484820272100297322503865768345226863290689192230774296954744171867509605759409175 : Int) * 99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 * 2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) = N3.frac (-52976571747131356301396555582451574150070474856191434983189403249962328221888928484820272100297322503865768345226863290689192230774296954744171867509605759409175) (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-52976571747131356301396555582451574150070474856191434983189403249962328221888928484820272100297322503865768345226863290689192230774296954744171867509605759409175 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) * (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Int) = (34253895736593855383281031637503191048257107957944922320704401005219346220327369636784990617410111460921192880330548232858850044570329099405819888932147807132101272478309596157 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogK : Rat) * L2.lo)) = N3.frac (34253895736593855383281031637503191048257107957944922320704401005219346220327369636784990617410111460921192880330548232858850044570329099405819888932147807132101272478309596157) (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29405357678752486414483504438853896388440293118959013649248002605215371944624230187845961203787997988265163512820877128067065384800327400 : Int) * 2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 + (65751405246906369012476152946520997448708158899812326288915907040362742449708368073193641408088425201237061000773976541151019187943637371063232421875 : Int) * 99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521) * (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) = (-52976571737005639893372974754530246596306241249090378512618305001469278537673066147565183417025501727020150864236355896569999843437039999800851712365867966440425 : Int) * 99948017737280568754772595920200202212210905902118907095778750183917788145111532703043367307770853573671852451111580923400435112599455521 * 2338518683930982955467820207324010044763653928085105025411492122758050659541359439211991309746274460987275061250103968362112158358698385043970091558369750941696 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) = N3.frac (-52976571737005639893372974754530246596306241249090378512618305001469278537673066147565183417025501727020150864236355896569999843437039999800851712365867966440425) (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (819270961501 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-52976571737005639893372974754530246596306241249090378512618305001469278537673066147565183417025501727020150864236355896569999843437039999800851712365867966440425 : Int) * 819270961501 + (1 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) * (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) = (-52976571736785851878022370997587896391688368407222073773953788350932506916966925534324397222986714786984776076262762126118409863833654476641409925992695926137833 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 * 819270961501 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) / q11EdgeS005G025082P07LogDown)) = N3.frac (-52976571736785851878022370997587896391688368407222073773953788350932506916966925534324397222986714786984776076262762126118409863833654476641409925992695926137833) (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-52976571736785851878022370997587896391688368407222073773953788350932506916966925534324397222986714786984776076262762126118409863833654476641409925992695926137833 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592) * (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Int) = (34253895741526976312786499301995971469491776978089055880256792177386349085107169977412777624787398559662874742119567005969622438110187194415931019508534072371687004485333632003 : Int) * 180065938662685687571022155963948773446801352462553086956684893452369900784684676819323330850463133496020179716258005563882636193619775648385697049994470822510592 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) / q11EdgeS005G025082P07LogDown)) + ((q11EdgeS005G025082P07LogK : Rat) * L2.hi)) = N3.frac (34253895741526976312786499301995971469491776978089055880256792177386349085107169977412777624787398559662874742119567005969622438110187194415931019508534072371687004485333632003) (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (438639903854 : Int) * 85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 ≤ (34253895736593855383281031637503191048257107957944922320704401005219346220327369636784990617410111460921192880330548232858850044570329099405819888932147807132101272478309596157 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (34253895736593855383281031637503191048257107957944922320704401005219346220327369636784990617410111460921192880330548232858850044570329099405819888932147807132101272478309596157 : Int) * 1099511627776 < ((438639903854 : Int)+1) * 85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogK : Rat) * L2.lo))) = N3.frac (438639903854) 1099511627776 := root129_rdn_cert (438639903854 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((438639903919 : Int)-1) * 85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 < (34253895741526976312786499301995971469491776978089055880256792177386349085107169977412777624787398559662874742119567005969622438110187194415931019508534072371687004485333632003 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (34253895741526976312786499301995971469491776978089055880256792177386349085107169977412777624787398559662874742119567005969622438110187194415931019508534072371687004485333632003 : Int) * 1099511627776 ≤ (438639903919 : Int) * 85862130481093257699500158292745959018135715705181640127508589483437490837423647317563691544753615139017190797928812772694891068277252029602859997746692096000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) / q11EdgeS005G025082P07LogDown)) + ((q11EdgeS005G025082P07LogK : Rat) * L2.hi))) = N3.frac (438639903919) 1099511627776 := root129_rup_cert (438639903919 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082P07LogPositive.lo = N3.frac (219319951927) (549755813888) := by simp only [q11EdgeS005G025082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082P07LogPositive.hi = N3.frac (438639903919) (1099511627776) := by simp only [q11EdgeS005G025082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (438639903854 : Int) * 549755813888 = (219319951927 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogK : Rat) * L2.lo))) = q11EdgeS005G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (438639903919 : Int) * 1099511627776 = (438639903919 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082P07LogY * q11EdgeS005G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P07LogY) * q11EdgeS005G025082P07LogP6) / ((1 : Rat) - (q11EdgeS005G025082P07LogY ^ 2))))) + ((q11EdgeS005G025082P07LogUp - q11EdgeS005G025082P07LogDown) / q11EdgeS005G025082P07LogDown)) + ((q11EdgeS005G025082P07LogK : Rat) * L2.hi))) = q11EdgeS005G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082P07LogValue : QI := ⟨((219319951927 : Rat) / 549755813888), ((438639903919 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P07LogValue_exact : logI q11EdgeS005G025082P07LogArgument = q11EdgeS005G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P07LogArgument q11EdgeS005G025082P07LogK q11EdgeS005G025082P07LogPositive q11EdgeS005G025082P07LogValue q11EdgeS005G025082P07LogK_exact q11EdgeS005G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07LogArgument = N3.frac (39501359241110692658616689623346867396084249) (26506617370487578518731479589079433031640625) := by simp only [q11EdgeS005G025082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26506617370487578518731479589079433031640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 26506617370487578518731479589079433031640625 < (39501359241110692658616689623346867396084249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P07LogPositive.lo = N3.frac (219319951927) (549755813888) := by simp only [q11EdgeS005G025082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P07LogPositive.hi = N3.frac (438639903919) (1099511627776) := by simp only [q11EdgeS005G025082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P07LogValue.lo = N3.frac (219319951927) (549755813888) := by simp only [q11EdgeS005G025082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P07LogValue.hi = N3.frac (438639903919) (1099511627776) := by simp only [q11EdgeS005G025082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (219319951927 : Int) * 549755813888 = (219319951927 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P07LogPositive.lo = q11EdgeS005G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (438639903919 : Int) * 1099511627776 = (438639903919 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P07LogPositive.hi = q11EdgeS005G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P07AtanMagnitude : Rat := ((21691870495527885217 : Rat) / 16814163981250000000)
def q11EdgeS005G025082P07AtanReduced : Rat := ((16814163981250000000 : Rat) / 21691870495527885217)
def q11EdgeS005G025082P07AtanRatio : Rat := ((2181044438416344349 : Rat) / 137209973925861540868)
def q11EdgeS005G025082P07AtanDown : Rat := ((17477473773 : Rat) / 1099511627776)
def q11EdgeS005G025082P07AtanUp : Rat := ((8738736887 : Rat) / 549755813888)
def q11EdgeS005G025082P07AtanIndex : Nat := 3
theorem q11EdgeS005G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P07AtanArgument = q11EdgeS005G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P07AtanArgument = N3.frac (-21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (16814163981250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-21691870495527885217 : Int) * 1 < (0 : Int) * 16814163981250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P07AtanArgument) = N3.frac (21691870495527885217) (16814163981250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-21691870495527885217) (16814163981250000000))
  have hBridge8 : q11EdgeS005G025082P07AtanMagnitude = N3.frac (21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21691870495527885217 : Int) * 16814163981250000000 = (21691870495527885217 : Int) * 16814163981250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P07AtanArgument) = q11EdgeS005G025082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P07AtanMagnitude = q11EdgeS005G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P07AtanMagnitude = N3.frac (21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (16814163981250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 16814163981250000000 < (21691870495527885217 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (16814163981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 16814163981250000000 * (21691870495527885217 : Int) = (16814163981250000000 : Int) * 1 * (21691870495527885217 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082P07AtanMagnitude) = N3.frac (16814163981250000000) (21691870495527885217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082P07AtanReduced = N3.frac (16814163981250000000) (21691870495527885217) := by simp only [q11EdgeS005G025082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (16814163981250000000 : Int) * 21691870495527885217 = (16814163981250000000 : Int) * 21691870495527885217 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082P07AtanMagnitude) = q11EdgeS005G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082P07AtanIndex_exact : atIdx q11EdgeS005G025082P07AtanReduced = q11EdgeS005G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P07AtanReduced = N3.frac (16814163981250000000) (21691870495527885217) := by simp only [q11EdgeS005G025082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (21691870495527885217 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 21691870495527885217 ≤ (16814163981250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (21691870495527885217 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 21691870495527885217 ≤ (16814163981250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (21691870495527885217 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 21691870495527885217 ≤ (16814163981250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082P07AtanIndex]
theorem q11EdgeS005G025082P07AtanRatio_exact : (q11EdgeS005G025082P07AtanReduced - (q11EdgeS005G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P07AtanReduced * ((q11EdgeS005G025082P07AtanIndex : Rat) / 4)) = q11EdgeS005G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P07AtanReduced = N3.frac (16814163981250000000) (21691870495527885217) := by simp only [q11EdgeS005G025082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (86767481982111540868 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16814163981250000000 : Int) * 4 - (3 : Int) * 21691870495527885217) * (86767481982111540868 : Int) = (2181044438416344349 : Int) * 21691870495527885217 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P07AtanReduced - ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2181044438416344349) (86767481982111540868) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16814163981250000000 : Int) * (3 : Int) * (21691870495527885217 : Int) = (12610622985937500000 : Int) * 21691870495527885217 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P07AtanReduced * ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (12610622985937500000) (21691870495527885217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21691870495527885217 + (12610622985937500000 : Int) * 1) * (21691870495527885217 : Int) = (34302493481465385217 : Int) * 1 * 21691870495527885217 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P07AtanReduced * ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34302493481465385217) (21691870495527885217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (86767481982111540868 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21691870495527885217 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137209973925861540868 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34302493481465385217 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2181044438416344349 : Int) * 21691870495527885217 * (137209973925861540868 : Int) = (2181044438416344349 : Int) * 86767481982111540868 * (34302493481465385217 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P07AtanReduced - ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P07AtanReduced * ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2181044438416344349) (137209973925861540868) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P07AtanRatio = N3.frac (2181044438416344349) (137209973925861540868) := by simp only [q11EdgeS005G025082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (137209973925861540868 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (137209973925861540868 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2181044438416344349 : Int) * 137209973925861540868 = (2181044438416344349 : Int) * 137209973925861540868 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P07AtanReduced - ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P07AtanReduced * ((q11EdgeS005G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P07AtanDown_exact : rdn q11EdgeS005G025082P07AtanRatio = q11EdgeS005G025082P07AtanDown := by
  have hBridge1 : q11EdgeS005G025082P07AtanRatio = N3.frac (2181044438416344349) (137209973925861540868) := by simp only [q11EdgeS005G025082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (137209973925861540868 : Nat) := by decide +kernel
  have hInt3 : (17477473773 : Int) * 137209973925861540868 ≤ (2181044438416344349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2181044438416344349 : Int) * 1099511627776 < ((17477473773 : Int)+1) * 137209973925861540868 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P07AtanRatio) = N3.frac (17477473773) 1099511627776 := root129_rdn_cert (17477473773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (17477473773 : Int) * 1099511627776 = (17477473773 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P07AtanRatio) = q11EdgeS005G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P07AtanUp_exact : rup q11EdgeS005G025082P07AtanRatio = q11EdgeS005G025082P07AtanUp := by
  have hBridge1 : q11EdgeS005G025082P07AtanRatio = N3.frac (2181044438416344349) (137209973925861540868) := by simp only [q11EdgeS005G025082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (137209973925861540868 : Nat) := by decide +kernel
  have hInt3 : ((17477473774 : Int)-1) * 137209973925861540868 < (2181044438416344349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2181044438416344349 : Int) * 1099511627776 ≤ (17477473774 : Int) * 137209973925861540868 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P07AtanRatio) = N3.frac (17477473774) 1099511627776 := root129_rup_cert (17477473774 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P07AtanUp = N3.frac (8738736887) (549755813888) := by simp only [q11EdgeS005G025082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (17477473774 : Int) * 549755813888 = (8738736887 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P07AtanRatio) = q11EdgeS005G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P07AtanH0 : Rat := ((994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G025082P07AtanH1 : Rat := ((822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G025082P07AtanH2 : Rat := ((136022674978413088646742918365130761894520496484066597383414120901769031157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G025082P07AtanH3 : Rat := ((16073359259619464829906428067511988904377611547511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G025082P07AtanH4 : Rat := ((13295434856955547796068175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P07AtanP1 : Rat := ((305462089485902855529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082P07AtanP2 : Rat := ((93307088113093723838008665173236245869841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082P07AtanP3 : Rat := ((28501778098870857691595477371214838386640399292128674361200889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082P07AtanP4 : Rat := ((8706212692144636097591734903711148679995758379372559508091237227606002930713365281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082P07AtanP5 : Rat := ((2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082P07AtanP6 : Rat := ((812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082P07AtanH6_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 6 0 = q11EdgeS005G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P07AtanH5_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 5 1 = q11EdgeS005G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-305462089485902855529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH6)) = q11EdgeS005G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 5 0 q11EdgeS005G025082P07AtanH6 q11EdgeS005G025082P07AtanH5 q11EdgeS005G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_49c7fd31b9051552 : q11EdgeS005G025082P07AtanH4 = N3.frac (13295434856955547796068175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanH4_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 4 2 = q11EdgeS005G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH4 = N3.frac (13295434856955547796068175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49c7fd31b9051552
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-305462089485902855529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-305462089485902855529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH5) = N3.frac (-305462089485902855529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-305462089485902855529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295434856955547796068175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH5)) = N3.frac (13295434856955547796068175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295434856955547796068175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295434856955547796068175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH5)) = q11EdgeS005G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 4 1 q11EdgeS005G025082P07AtanH5 q11EdgeS005G025082P07AtanH4 q11EdgeS005G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06755c8b3355ca8c : q11EdgeS005G025082P07AtanH3 = N3.frac (16073359259619464829906428067511988904377611547511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanH3_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 3 3 = q11EdgeS005G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH3 = N3.frac (16073359259619464829906428067511988904377611547511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06755c8b3355ca8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH4 = N3.frac (13295434856955547796068175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49c7fd31b9051552
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-305462089485902855529 : Int) * (13295434856955547796068175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-451250145781038619157870338160615976806632175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH4) = N3.frac (-451250145781038619157870338160615976806632175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-451250145781038619157870338160615976806632175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073359259619464829906428067511988904377611547511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH4)) = N3.frac (16073359259619464829906428067511988904377611547511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073359259619464829906428067511988904377611547511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073359259619464829906428067511988904377611547511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH4)) = q11EdgeS005G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 3 2 q11EdgeS005G025082P07AtanH4 q11EdgeS005G025082P07AtanH3 q11EdgeS005G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f26ab3f4bd792130 : q11EdgeS005G025082P07AtanH2 = N3.frac (136022674978413088646742918365130761894520496484066597383414120901769031157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanH2_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 2 4 = q11EdgeS005G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH2 = N3.frac (136022674978413088646742918365130761894520496484066597383414120901769031157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f26ab3f4bd792130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH3 = N3.frac (16073359259619464829906428067511988904377611547511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06755c8b3355ca8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-305462089485902855529 : Int) * (16073359259619464829906428067511988904377611547511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4909801904500946234197838414792764839152715071212478389911319552538319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH3) = N3.frac (-4909801904500946234197838414792764839152715071212478389911319552538319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4909801904500946234197838414792764839152715071212478389911319552538319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136022674978413088646742918365130761894520496484066597383414120901769031157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH3)) = N3.frac (136022674978413088646742918365130761894520496484066597383414120901769031157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136022674978413088646742918365130761894520496484066597383414120901769031157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136022674978413088646742918365130761894520496484066597383414120901769031157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH3)) = q11EdgeS005G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 2 3 q11EdgeS005G025082P07AtanH3 q11EdgeS005G025082P07AtanH2 q11EdgeS005G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f0bb0756853492f : q11EdgeS005G025082P07AtanH1 = N3.frac (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanH1_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 1 5 = q11EdgeS005G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH1 = N3.frac (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f0bb0756853492f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH2 = N3.frac (136022674978413088646742918365130761894520496484066597383414120901769031157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f26ab3f4bd792130
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-305462089485902855529 : Int) * (136022674978413088646742918365130761894520496484066597383414120901769031157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-41549770516367898151680253096170301665237801977367029191686375641560613062034123719806070717053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH2) = N3.frac (-41549770516367898151680253096170301665237801977367029191686375641560613062034123719806070717053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-41549770516367898151680253096170301665237801977367029191686375641560613062034123719806070717053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH2)) = N3.frac (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH2)) = q11EdgeS005G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 1 4 q11EdgeS005G025082P07AtanH2 q11EdgeS005G025082P07AtanH1 q11EdgeS005G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e2f369721a29b1b : q11EdgeS005G025082P07AtanH0 = N3.frac (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanH0_exact : hsum (-q11EdgeS005G025082P07AtanDown ^ 2) 0 6 = q11EdgeS005G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge8 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (-305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P07AtanH0 = N3.frac (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e2f369721a29b1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P07AtanH1 = N3.frac (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f0bb0756853492f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-305462089485902855529 : Int) * (822230359518001278027628316115989053217045527701379215342035959884629912586360509387680985258430601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-83720067885704594361140750076212808751009289544012743008819328715287977142353747342582457983843872758451024015658547643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH1) = N3.frac (-83720067885704594361140750076212808751009289544012743008819328715287977142353747342582457983843872758451024015658547643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-83720067885704594361140750076212808751009289544012743008819328715287977142353747342582457983843872758451024015658547643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH1)) = N3.frac (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P07AtanDown ^ 2)) * q11EdgeS005G025082P07AtanH1)) = q11EdgeS005G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P07AtanDown ^ 2) 0 5 q11EdgeS005G025082P07AtanH1 q11EdgeS005G025082P07AtanH0 q11EdgeS005G025082P07AtanH1_exact hBridge33
theorem q11EdgeS005G025082P07AtanP0_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a08ec6874fa1ca2b : q11EdgeS005G025082P07AtanP1 = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP1_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP1 = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a08ec6874fa1ca2b
  have hBridge2 : q11EdgeS005G025082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP0 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305462089485902855529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (305462089485902855529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP0 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 0 q11EdgeS005G025082P07AtanP0 q11EdgeS005G025082P07AtanP1 q11EdgeS005G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fdc4d9afda073c70 : q11EdgeS005G025082P07AtanP2 = N3.frac (93307088113093723838008665173236245869841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP2_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP2 = N3.frac (93307088113093723838008665173236245869841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdc4d9afda073c70
  have hBridge2 : q11EdgeS005G025082P07AtanP1 = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a08ec6874fa1ca2b
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305462089485902855529 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93307088113093723838008665173236245869841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP1 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (93307088113093723838008665173236245869841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93307088113093723838008665173236245869841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93307088113093723838008665173236245869841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP1 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 1 q11EdgeS005G025082P07AtanP1 q11EdgeS005G025082P07AtanP2 q11EdgeS005G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de3bd979c07471b2 : q11EdgeS005G025082P07AtanP3 = N3.frac (28501778098870857691595477371214838386640399292128674361200889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP3_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP3 = N3.frac (28501778098870857691595477371214838386640399292128674361200889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3bd979c07471b2
  have hBridge2 : q11EdgeS005G025082P07AtanP2 = N3.frac (93307088113093723838008665173236245869841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdc4d9afda073c70
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93307088113093723838008665173236245869841 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28501778098870857691595477371214838386640399292128674361200889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP2 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (28501778098870857691595477371214838386640399292128674361200889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28501778098870857691595477371214838386640399292128674361200889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28501778098870857691595477371214838386640399292128674361200889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP2 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 2 q11EdgeS005G025082P07AtanP2 q11EdgeS005G025082P07AtanP3 q11EdgeS005G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb888c1338de61d5 : q11EdgeS005G025082P07AtanP4 = N3.frac (8706212692144636097591734903711148679995758379372559508091237227606002930713365281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP4_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP4 = N3.frac (8706212692144636097591734903711148679995758379372559508091237227606002930713365281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb888c1338de61d5
  have hBridge2 : q11EdgeS005G025082P07AtanP3 = N3.frac (28501778098870857691595477371214838386640399292128674361200889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3bd979c07471b2
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28501778098870857691595477371214838386640399292128674361200889 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8706212692144636097591734903711148679995758379372559508091237227606002930713365281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP3 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (8706212692144636097591734903711148679995758379372559508091237227606002930713365281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8706212692144636097591734903711148679995758379372559508091237227606002930713365281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8706212692144636097591734903711148679995758379372559508091237227606002930713365281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP3 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 3 q11EdgeS005G025082P07AtanP3 q11EdgeS005G025082P07AtanP4 q11EdgeS005G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23ef90fd4293592a : q11EdgeS005G025082P07AtanP5 = N3.frac (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP5_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP5 = N3.frac (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23ef90fd4293592a
  have hBridge2 : q11EdgeS005G025082P07AtanP4 = N3.frac (8706212692144636097591734903711148679995758379372559508091237227606002930713365281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb888c1338de61d5
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8706212692144636097591734903711148679995758379372559508091237227606002930713365281 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP4 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP4 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 4 q11EdgeS005G025082P07AtanP4 q11EdgeS005G025082P07AtanP5 q11EdgeS005G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f682a8ff4ebd618f : q11EdgeS005G025082P07AtanP6 = N3.frac (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanP6_exact : (q11EdgeS005G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P07AtanP6 = N3.frac (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f682a8ff4ebd618f
  have hBridge2 : q11EdgeS005G025082P07AtanP5 = N3.frac (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23ef90fd4293592a
  have hBridge3 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17477473773 : Int) * (17477473773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305462089485902855529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P07AtanDown ^ 2) = (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanDown) := pow_two q11EdgeS005G025082P07AtanDown
  have hBridge10 : (q11EdgeS005G025082P07AtanDown ^ 2) = N3.frac (305462089485902855529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2659417920451188040471080479722216438123521868705014572763417682466109873312132951529898936043147488649 : Int) * (305462089485902855529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P07AtanP5 * (q11EdgeS005G025082P07AtanDown ^ 2)) = N3.frac (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P07AtanP5 * (q11EdgeS005G025082P07AtanDown ^ 2)) = q11EdgeS005G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P07AtanDown ^ 2) 5 q11EdgeS005G025082P07AtanP5 q11EdgeS005G025082P07AtanP6 q11EdgeS005G025082P07AtanP5_exact hBridge19
def q11EdgeS005G025082P07AtanSeries : QI := ⟨((273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803 : Rat) / (5005 * 2 ^ 520)), ((273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G025082P07AtanShifted : QI := ⟨((1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G025082P07AtanPositive : QI := ⟨((1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G025082P07AtanValue : QI := ⟨((-1002095872603 : Rat) / 1099511627776), ((-1002095872601 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b5f36cc2dee199c9 : q11EdgeS005G025082P07AtanSeries.lo = N3.frac (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_896928b017967608 : q11EdgeS005G025082P07AtanSeries.hi = N3.frac (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanSeries_exact : atser q11EdgeS005G025082P07AtanRatio = q11EdgeS005G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P07AtanRatio q11EdgeS005G025082P07AtanDown q11EdgeS005G025082P07AtanUp q11EdgeS005G025082P07AtanH0 q11EdgeS005G025082P07AtanP6 q11EdgeS005G025082P07AtanSeries
    q11EdgeS005G025082P07AtanDown_exact q11EdgeS005G025082P07AtanUp_exact q11EdgeS005G025082P07AtanH0_exact q11EdgeS005G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07AtanDown = N3.frac (17477473773) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P07AtanUp = N3.frac (8738736887) (549755813888) := by simp only [q11EdgeS005G025082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P07AtanH0 = N3.frac (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e2f369721a29b1b
  have hBridge7 : q11EdgeS005G025082P07AtanP6 = N3.frac (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f682a8ff4ebd618f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17477473773 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17477473773 : Int) * (994082482995574102423167740471083358808185720949707039696795032939434046499341506185070878554869221230064270185492126402117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (17374050524753864850178929931663030068466814475611601438334205060355629645155503636119893564088794955493383081271324484291000719177441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) = N3.frac (17374050524753864850178929931663030068466814475611601438334205060355629645155503636119893564088794955493383081271324484291000719177441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17477473773 : Int) * (812351354797274482966340024348502396340346378037020090597800870332939194065063662630684505232690068261971632848454214390321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) = N3.frac (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat)) = N3.frac (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17374050524753864850178929931663030068466814475611601438334205060355629645155503636119893564088794955493383081271324484291000719177441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) - ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat))) = N3.frac (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17374050524753864850178929931663030068466814475611601438334205060355629645155503636119893564088794955493383081271324484291000719177441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14197849497930382507926343017351132043866055003877561856497148602720518542275907419203108625241821930286188906378843815598154462551133 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273051197518632574245765179430430189112367306906942136656872025367004169305339860446506397901060252684221563002342589514036655276677218755949869476152655669213 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) + ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat))) = N3.frac (273051197518632574245765179430430189112367306906942136656872025367004169305339860446506397901060252684221563002342589514036655276677218755949869476152655669213) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((8738736887 : Int) * 1099511627776 - (17477473773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P07AtanUp - q11EdgeS005G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((273051197518632574245765179430430189112367306906942136656872025367004169305339860446506397901060252684221563002342589514036655276677218755949869476152655669213 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) + ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P07AtanUp - q11EdgeS005G025082P07AtanDown)) = N3.frac (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P07AtanSeries.lo = N3.frac (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f36cc2dee199c9
  have hBridge52 : q11EdgeS005G025082P07AtanSeries.hi = N3.frac (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_896928b017967608
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) - ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat))) = q11EdgeS005G025082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanH0) + ((q11EdgeS005G025082P07AtanDown * q11EdgeS005G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P07AtanUp - q11EdgeS005G025082P07AtanDown)) = q11EdgeS005G025082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efc2ddd13154771a : q11EdgeS005G025082P07AtanShifted.lo = N3.frac (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_682102aa43892824 : q11EdgeS005G025082P07AtanShifted.hi = N3.frac (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanShifted_exact : atanS q11EdgeS005G025082P07AtanReduced = q11EdgeS005G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P07AtanReduced q11EdgeS005G025082P07AtanRatio q11EdgeS005G025082P07AtanIndex q11EdgeS005G025082P07AtanSeries q11EdgeS005G025082P07AtanShifted
    q11EdgeS005G025082P07AtanIndex_exact q11EdgeS005G025082P07AtanRatio_exact q11EdgeS005G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P07AtanSeries.lo = N3.frac (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f36cc2dee199c9
  have hBridge9 : q11EdgeS005G025082P07AtanSeries.hi = N3.frac (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_896928b017967608
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (273051197518632574245754247086316782717836203622818776285198248504651183582710357642082303101782700235508776608701153311150334911219307046211858897216491296803 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082P07AtanSeries.lo) = N3.frac (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (273051197534256925740096720548495083247482104267213870360910205977054249888264845999299324829762384730054340317997523304299295424268935874224707344110638000093 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082P07AtanSeries.hi) = N3.frac (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P07AtanShifted.lo = N3.frac (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc2ddd13154771a
  have hBridge21 : q11EdgeS005G025082P07AtanShifted.hi = N3.frac (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682102aa43892824
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082P07AtanSeries.lo) = q11EdgeS005G025082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082P07AtanSeries.hi) = q11EdgeS005G025082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_99c010b44835528e : q11EdgeS005G025082P07AtanPositive.lo = N3.frac (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c920089d3a17d2e1 : q11EdgeS005G025082P07AtanPositive.hi = N3.frac (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P07AtanPositive_exact : atanP q11EdgeS005G025082P07AtanMagnitude = q11EdgeS005G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P07AtanMagnitude q11EdgeS005G025082P07AtanReduced q11EdgeS005G025082P07AtanShifted q11EdgeS005G025082P07AtanPositive
    q11EdgeS005G025082P07AtanReduced_exact q11EdgeS005G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07AtanMagnitude = N3.frac (21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16814163981250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 16814163981250000000 < (21691870495527885217 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082P07AtanShifted.lo = N3.frac (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc2ddd13154771a
  have hBridge24 : q11EdgeS005G025082P07AtanShifted.hi = N3.frac (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682102aa43892824
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1080308649505431637889024204804202704938258443118607403493450930665502497304344198060933737979211001025829621412356773831438961521466641370016778248184456816844955112563744589 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P07AtanShifted.hi) = N3.frac (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1080308649503941583614320069900613918685150599014403580346446925299080636791366203794058581238599703536188215428426981425644851744749759648973120351964875441300314904720105651 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P07AtanShifted.lo) = N3.frac (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082P07AtanPositive.lo = N3.frac (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99c010b44835528e
  have hBridge46 : q11EdgeS005G025082P07AtanPositive.hi = N3.frac (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c920089d3a17d2e1
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P07AtanShifted.hi) = q11EdgeS005G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P07AtanShifted.lo) = q11EdgeS005G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082P07AtanValue_exact : atanI q11EdgeS005G025082P07AtanArgument = q11EdgeS005G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P07AtanArgument q11EdgeS005G025082P07AtanMagnitude q11EdgeS005G025082P07AtanPositive q11EdgeS005G025082P07AtanValue
    q11EdgeS005G025082P07AtanMagnitude_exact q11EdgeS005G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07AtanArgument = N3.frac (-21691870495527885217) (16814163981250000000) := by simp only [q11EdgeS005G025082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (16814163981250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-21691870495527885217 : Int) * 1 < (0 : Int) * 16814163981250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P07AtanPositive.lo = N3.frac (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99c010b44835528e
  have hBridge10 : q11EdgeS005G025082P07AtanPositive.hi = N3.frac (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c920089d3a17d2e1
  have hBridge11 : (-q11EdgeS005G025082P07AtanPositive.hi) = N3.frac (-1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1002095872603 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1089220588664804001277046359920791215542652858820087365575058453354325483054368222960481437214269327821958868509966560610076493342703134148087885201417151113598569328983146496 rfl
  have hInt14 : (-1493177236991669186390868104302912671558938831972121548519506591051432927753727027588891543331334922480371259755157826439872932788916358918405642719053974326313964150255198029 : Int) * 1099511627776 < ((-1002095872603 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 549111410587215004664555083341422160141776485224466561561328876377789482046171391758595243994845702832059916895877254930036743558512505075103042857065536886401430671016853503 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P07AtanPositive.hi)) = N3.frac (-1002095872603) 1099511627776 := root129_rdn_cert (-1002095872603 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P07AtanPositive.lo) = N3.frac (-1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1002095872601 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1089220599474140840653727272340013542132749349077467947305447408424776023962226789590389780514878542667842524514709182669086614681723090601664140070710023984109038974558797823 rfl
  have hInt19 : (-1493177236990179132107972309403063790276122980651606658494080438964788297605067096673355811765220926917134470365182458880808729085170258119661418638328314754653369302119145651 : Int) * 1099511627776 ≤ (-1002095872601 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 549111399777878165287874170922199833551679994967085979830939921307338941138312825128686900694236487986176260891134632871026622219492548621526787987772664015890961025441202176 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P07AtanPositive.lo)) = N3.frac (-1002095872601) 1099511627776 := root129_rup_cert (-1002095872601 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P07AtanValue.lo = N3.frac (-1002095872603) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P07AtanValue.hi = N3.frac (-1002095872601) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1002095872603 : Int) * 1099511627776 = (-1002095872603 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P07AtanPositive.hi)) = q11EdgeS005G025082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1002095872601 : Int) * 1099511627776 = (-1002095872601 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P07AtanPositive.lo)) = q11EdgeS005G025082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P07 : EV := ⟨⟨((24948456049 : Rat) / 274877906944), ((49896912115 : Rat) / 549755813888)⟩, ⟨((219319951927 : Rat) / 1099511627776), ((438639903919 : Rat) / 2199023255552)⟩, ⟨((-1002095872603 : Rat) / 1099511627776), ((-1002095872601 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G025082P07AtU_exact : edge q11EdgeS005G025082P07U q11EdgeS005G025082Y = q11EdgeS005G025082P07 := by
  refine q11Edge082_exact q11EdgeS005G025082P07U q11EdgeS005G025082Y q11EdgeS005G025082P07LogArgument q11EdgeS005G025082P07AtanArgument q11EdgeS005G025082P07LogValue q11EdgeS005G025082P07AtanValue q11EdgeS005G025082P07
    q11EdgeS005G025082P07LogArgument_exact q11EdgeS005G025082P07AtanArgument_exact q11EdgeS005G025082P07LogValue_exact q11EdgeS005G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P07U = N3.frac (-4967438343475885714693) (5148457766213837605625) := by simp only [q11EdgeS005G025082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5148457766213837605625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4967438343475885714693 : Int) * 1 < (0 : Int) * 5148457766213837605625 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P07LogValue.lo = N3.frac (219319951927) (549755813888) := by simp only [q11EdgeS005G025082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P07LogValue.hi = N3.frac (438639903919) (1099511627776) := by simp only [q11EdgeS005G025082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (219319951927 : Int) * (1099511627776 : Int) = (219319951927 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) = N3.frac (219319951927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (438639903919 : Int) * (2199023255552 : Int) = (438639903919 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) = N3.frac (438639903919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P07AtanValue.lo = N3.frac (-1002095872603) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P07AtanValue.hi = N3.frac (-1002095872601) (1099511627776) := by simp only [q11EdgeS005G025082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((438639903919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1760383351633 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1760383351633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (11321578358131530884512932167680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4967438343475885714693 : Int) * (-1760383351633 : Int) * (11321578358131530884512932167680000 : Int) = (8744595760118357153544528933643669 : Int) * 5148457766213837605625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (8744595760118357153544528933643669) (11321578358131530884512932167680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-1002095872603 : Int) * (70759864738322068028205826048 : Int) = (-48231419885695864290985859375 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.lo) = N3.frac (-48231419885695864290985859375) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11321578358131530884512932167680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11321578358131530884512932167680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8744595760118357153544528933643669 : Int) * 70759864738322068028205826048 + (-48231419885695864290985859375 : Int) * 11321578358131530884512932167680000) * (11321578358131530884512932167680000 : Int) = (1027568578407018866986791433643669 : Int) * 11321578358131530884512932167680000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.lo)) = N3.frac (1027568578407018866986791433643669) (11321578358131530884512932167680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((219319951927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-880191675849 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-880191675849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5148457766213837605625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4967438343475885714693 : Int) * (-880191675849 : Int) * (5660789179065765442256466083840000 : Int) = (4372297880220620322935230752549357 : Int) * 5148457766213837605625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (4372297880220620322935230752549357) (5660789179065765442256466083840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-1002095872601 : Int) * (70759864738322068028205826048 : Int) = (-48231419885599603202193203125 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.hi) = N3.frac (-48231419885599603202193203125) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4372297880220620322935230752549357 : Int) * 70759864738322068028205826048 + (-48231419885599603202193203125 : Int) * 5660789179065765442256466083840000) * (5660789179065765442256466083840000 : Int) = (513784289372652066759774502549357 : Int) * 5660789179065765442256466083840000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.hi)) = N3.frac (513784289372652066759774502549357) (5660789179065765442256466083840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11321578358131530884512932167680000 : Nat) := by decide +kernel
  have hInt79 : (99793824196 : Int) * 11321578358131530884512932167680000 ≤ (1027568578407018866986791433643669 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1027568578407018866986791433643669 : Int) * 1099511627776 < ((99793824196 : Int)+1) * 11321578358131530884512932167680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.lo))) = N3.frac (99793824196) 1099511627776 := root129_rdn_cert (99793824196 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5660789179065765442256466083840000 : Nat) := by decide +kernel
  have hInt83 : ((99793824230 : Int)-1) * 5660789179065765442256466083840000 < (513784289372652066759774502549357 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (513784289372652066759774502549357 : Int) * 1099511627776 ≤ (99793824230 : Int) * 5660789179065765442256466083840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.hi))) = N3.frac (99793824230) 1099511627776 := root129_rup_cert (99793824230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P07.g.lo = N3.frac (24948456049) (274877906944) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99793824196 : Int) * 274877906944 = (24948456049 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.lo))) = q11EdgeS005G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P07.g.hi = N3.frac (49896912115) (549755813888) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (99793824230 : Int) * 549755813888 = (49896912115 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P07AtanValue.hi))) = q11EdgeS005G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P07.l.lo = N3.frac (219319951927) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (219319951927 : Int) * 1099511627776 = (219319951927 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.lo) = q11EdgeS005G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P07.l.hi = N3.frac (438639903919) (2199023255552) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (438639903919 : Int) * 2199023255552 = (438639903919 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P07LogValue.hi) = q11EdgeS005G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P07.a.lo = N3.frac (-1002095872603) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1002095872603 : Int) * 1099511627776 = (-1002095872603 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P07AtanValue.lo = q11EdgeS005G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P07.a.hi = N3.frac (-1002095872601) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1002095872601 : Int) * 1099511627776 = (-1002095872601 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P07AtanValue.hi = q11EdgeS005G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P07_exact : edge (q11EdgeS005G025082X - pinnedEdge 7) q11EdgeS005G025082Y = q11EdgeS005G025082P07 := by
  rw [q11EdgeS005G025082P07U_exact]
  exact q11EdgeS005G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
