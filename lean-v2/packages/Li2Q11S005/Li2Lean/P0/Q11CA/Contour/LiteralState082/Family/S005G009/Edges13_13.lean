/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082F04U : Rat := ((933359431873183517861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082F04LogArgument : Rat := ((908250444052453122003943612546111306015321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082F04AtanArgument : Rat := ((933359431873183517861 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082F04U_exact : q11EdgeS005G009082X + frequencyEdge 4 = q11EdgeS005G009082F04U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 2 + (9 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (933359431873183517861 : Int) * 168657192715339445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X + frequencyEdge 4) = N3.frac (933359431873183517861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082F04U = N3.frac (933359431873183517861) (168657192715339445000) := by simp only [q11EdgeS005G009082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (933359431873183517861 : Int) * 168657192715339445000 = (933359431873183517861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X + frequencyEdge 4) = q11EdgeS005G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082F04LogArgument_exact : q11EdgeS005G009082F04U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082F04LogArgument := by
  have hBridge1 : q11EdgeS005G009082F04U = N3.frac (933359431873183517861) (168657192715339445000) := by simp only [q11EdgeS005G009082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933359431873183517861 : Int) * (933359431873183517861 : Int) * (28445248654619148752787401572908025000000 : Int) = (871159829066631904541092050046111306015321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04U * q11EdgeS005G009082F04U) = N3.frac (871159829066631904541092050046111306015321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04U ^ 2) = (q11EdgeS005G009082F04U * q11EdgeS005G009082F04U) := pow_two q11EdgeS005G009082F04U
  have hBridge8 : (q11EdgeS005G009082F04U ^ 2) = N3.frac (871159829066631904541092050046111306015321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((871159829066631904541092050046111306015321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082F04U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082F04LogArgument = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 = (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082F04U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082F04AtanArgument_exact : q11EdgeS005G009082F04U / q11EdgeS005G009082Y = q11EdgeS005G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G009082F04U = N3.frac (933359431873183517861) (168657192715339445000) := by simp only [q11EdgeS005G009082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (933359431873183517861 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (933359431873183517861 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04U / q11EdgeS005G009082Y) = N3.frac (933359431873183517861) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082F04AtanArgument = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (933359431873183517861 : Int) * 192589239018750000000 = (933359431873183517861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F04U / q11EdgeS005G009082Y) = q11EdgeS005G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082F04LogK : Int := 5
def q11EdgeS005G009082F04LogDown : Rat := ((274274695303 : Rat) / 274877906944)
def q11EdgeS005G009082F04LogUp : Rat := ((1097098781213 : Rat) / 1099511627776)
def q11EdgeS005G009082F04LogY : Rat := ((-603211641 : Rat) / 549152602247)
theorem q11EdgeS005G009082F04LogK_exact : logRed q11EdgeS005G009082F04LogArgument = q11EdgeS005G009082F04LogK := by
  have hBridge1 : q11EdgeS005G009082F04LogArgument = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7946120498281955024523676730401519479081 : Int) * 908250444052453122003943612546111306015321 + (-253717854910961560643422882319984866115909 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082F04LogArgument.num = (908250444052453122003943612546111306015321 : Int) ∧ q11EdgeS005G009082F04LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (7946120498281955024523676730401519479081) (-253717854910961560643422882319984866115909) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 908250444052453122003943612546111306015321 := by decide +kernel
  have hInt6 : (908250444052453122003943612546111306015321 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 908250444052453122003943612546111306015321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (910247956947812760089196850333056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (908250444052453122003943612546111306015321 : Int) * 1 * (910247956947812760089196850333056800000000 : Int) = (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (908250444052453122003943612546111306015321) (910247956947812760089196850333056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (910247956947812760089196850333056800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (908250444052453122003943612546111306015321 : Int) * 3 ≤ (4 : Int) * 910247956947812760089196850333056800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (910247956947812760089196850333056800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 910247956947812760089196850333056800000000 ≤ (908250444052453122003943612546111306015321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 908250444052453122003943612546111306015321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G009082F04LogDown_exact : rdn (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK) = q11EdgeS005G009082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogArgument = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910247956947812760089196850333056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (908250444052453122003943612546111306015321 : Int) * 1 * (910247956947812760089196850333056800000000 : Int) = (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK) = N3.frac (908250444052453122003943612546111306015321) (910247956947812760089196850333056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (910247956947812760089196850333056800000000 : Nat) := by decide +kernel
  have hInt17 : (1097098781212 : Int) * 910247956947812760089196850333056800000000 ≤ (908250444052453122003943612546111306015321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (908250444052453122003943612546111306015321 : Int) * 1099511627776 < ((1097098781212 : Int)+1) * 910247956947812760089196850333056800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK)) = N3.frac (1097098781212) 1099511627776 := root129_rdn_cert (1097098781212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F04LogDown = N3.frac (274274695303) (274877906944) := by simp only [q11EdgeS005G009082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1097098781212 : Int) * 274877906944 = (274274695303 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK)) = q11EdgeS005G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F04LogUp_exact : rup (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK) = q11EdgeS005G009082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogArgument = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910247956947812760089196850333056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (908250444052453122003943612546111306015321 : Int) * 1 * (910247956947812760089196850333056800000000 : Int) = (908250444052453122003943612546111306015321 : Int) * 28445248654619148752787401572908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK) = N3.frac (908250444052453122003943612546111306015321) (910247956947812760089196850333056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (910247956947812760089196850333056800000000 : Nat) := by decide +kernel
  have hInt17 : ((1097098781213 : Int)-1) * 910247956947812760089196850333056800000000 < (908250444052453122003943612546111306015321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (908250444052453122003943612546111306015321 : Int) * 1099511627776 ≤ (1097098781213 : Int) * 910247956947812760089196850333056800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK)) = N3.frac (1097098781213) 1099511627776 := root129_rup_cert (1097098781213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F04LogUp = N3.frac (1097098781213) (1099511627776) := by simp only [q11EdgeS005G009082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1097098781213 : Int) * 1099511627776 = (1097098781213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082F04LogArgument / pow2z q11EdgeS005G009082F04LogK)) = q11EdgeS005G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F04LogY_exact : logCoordinate q11EdgeS005G009082F04LogDown = q11EdgeS005G009082F04LogY := by
  have hBridge1 : q11EdgeS005G009082F04LogDown = N3.frac (274274695303) (274877906944) := by simp only [q11EdgeS005G009082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((274274695303 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-603211641 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082F04LogDown - (1 : Rat)) = N3.frac (-603211641) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((274274695303 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (549152602247 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F04LogDown + (1 : Rat)) = N3.frac (549152602247) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-603211641 : Int) * 274877906944 * (549152602247 : Int) = (-603211641 : Int) * 274877906944 * (549152602247 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082F04LogDown - (1 : Rat)) / (q11EdgeS005G009082F04LogDown + (1 : Rat))) = N3.frac (-603211641) (549152602247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082F04LogDown = ((q11EdgeS005G009082F04LogDown - (1 : Rat)) / (q11EdgeS005G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082F04LogDown = N3.frac (-603211641) (549152602247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-603211641 : Int) * 549152602247 = (-603211641 : Int) * 549152602247 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082F04LogDown = q11EdgeS005G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082F04LogH0 : Rat := ((960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148 : Rat) / 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865)
def q11EdgeS005G009082F04LogH1 : Rat := ((3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329 : Rat) / 9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955)
def q11EdgeS005G009082F04LogH2 : Rat := ((2111783415754879481646233681633139895438284353996775070527847032476621408 : Rat) / 10558907978704811165815126224404126823324243747171330704042686859296475665)
def q11EdgeS005G009082F04LogH3 : Rat := ((1000380635357564956212761188493131409398730992855 : Rat) / 7002657875886557914632053267233941482097453320237)
def q11EdgeS005G009082F04LogH4 : Rat := ((3317257660879724225155028 : Rat) / 29855289474910527155451891)
def q11EdgeS005G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F04LogP1 : Rat := ((363864283837912881 : Rat) / 301568580554651789449009)
def q11EdgeS005G009082F04LogP2 : Rat := ((132397217052877229025156642145720161 : Rat) / 90943608777747505384831860613427811455811082081)
def q11EdgeS005G009082F04LogP3 : Rat := ((48174618565077879603424098868805871397515964923293841 : Rat) / 27425735009622886144974353829621108632011022719925534296214771063107729)
def q11EdgeS005G009082F04LogP4 : Rat := ((17529023083346684934000726167695383610237323290275561866153089321865921 : Rat) / 8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561)
def q11EdgeS005G009082F04LogP5 : Rat := ((6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401 : Rat) / 2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049)
def q11EdgeS005G009082F04LogP6 : Rat := ((2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281 : Rat) / 752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441)
theorem q11EdgeS005G009082F04LogH6_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 6 0 = q11EdgeS005G009082F04LogH6 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082F04LogH5_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 5 1 = q11EdgeS005G009082F04LogH5 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 301568580554651789449009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH6)) = q11EdgeS005G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 5 0 q11EdgeS005G009082F04LogH6 q11EdgeS005G009082F04LogH5 q11EdgeS005G009082F04LogH6_exact hBridge32
theorem q11EdgeS005G009082F04LogH4_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 4 2 = q11EdgeS005G009082F04LogH4 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH4 = N3.frac (3317257660879724225155028) (29855289474910527155451891) := by simp only [q11EdgeS005G009082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3317254386101169683939099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (1 : Int) * (3317254386101169683939099 : Int) = (363864283837912881 : Int) * 301568580554651789449009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH5) = N3.frac (363864283837912881) (3317254386101169683939099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3317254386101169683939099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29855289474910527155451891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3317254386101169683939099 + (363864283837912881 : Int) * 9) * (29855289474910527155451891 : Int) = (3317257660879724225155028 : Int) * 9 * 3317254386101169683939099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH5)) = N3.frac (3317257660879724225155028) (29855289474910527155451891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29855289474910527155451891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29855289474910527155451891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3317257660879724225155028 : Int) * 29855289474910527155451891 = (3317257660879724225155028 : Int) * 29855289474910527155451891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH5)) = q11EdgeS005G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 4 1 q11EdgeS005G009082F04LogH5 q11EdgeS005G009082F04LogH4 q11EdgeS005G009082F04LogH5_exact hBridge32
theorem q11EdgeS005G009082F04LogH3_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 3 3 = q11EdgeS005G009082F04LogH3 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH3 = N3.frac (1000380635357564956212761188493131409398730992855) (7002657875886557914632053267233941482097453320237) := by simp only [q11EdgeS005G009082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH4 = N3.frac (3317257660879724225155028) (29855289474910527155451891) := by simp only [q11EdgeS005G009082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29855289474910527155451891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1000379696555222559233150466747705926013921902891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (3317257660879724225155028 : Int) * (1000379696555222559233150466747705926013921902891 : Int) = (134114620342425658674535060783340687012852 : Int) * 301568580554651789449009 * 29855289474910527155451891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH4) = N3.frac (134114620342425658674535060783340687012852) (1000379696555222559233150466747705926013921902891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1000379696555222559233150466747705926013921902891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7002657875886557914632053267233941482097453320237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1000379696555222559233150466747705926013921902891 + (134114620342425658674535060783340687012852 : Int) * 7) * (7002657875886557914632053267233941482097453320237 : Int) = (1000380635357564956212761188493131409398730992855 : Int) * 7 * 1000379696555222559233150466747705926013921902891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH4)) = N3.frac (1000380635357564956212761188493131409398730992855) (7002657875886557914632053267233941482097453320237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7002657875886557914632053267233941482097453320237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7002657875886557914632053267233941482097453320237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1000380635357564956212761188493131409398730992855 : Int) * 7002657875886557914632053267233941482097453320237 = (1000380635357564956212761188493131409398730992855 : Int) * 7002657875886557914632053267233941482097453320237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH4)) = q11EdgeS005G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 3 2 q11EdgeS005G009082F04LogH4 q11EdgeS005G009082F04LogH3 q11EdgeS005G009082F04LogH4_exact hBridge32
theorem q11EdgeS005G009082F04LogH2_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 2 4 = q11EdgeS005G009082F04LogH2 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH2 = N3.frac (2111783415754879481646233681633139895438284353996775070527847032476621408) (10558907978704811165815126224404126823324243747171330704042686859296475665) := by simp only [q11EdgeS005G009082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH3 = N3.frac (1000380635357564956212761188493131409398730992855) (7002657875886557914632053267233941482097453320237) := by simp only [q11EdgeS005G009082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7002657875886557914632053267233941482097453320237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2111781595740962233163025244880825364664848749434266140808537371859295133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (1000380635357564956212761188493131409398730992855 : Int) * (2111781595740962233163025244880825364664848749434266140808537371859295133 : Int) = (364002783449696641687350462906154687120912501785943861932123465255 : Int) * 301568580554651789449009 * 7002657875886557914632053267233941482097453320237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH3) = N3.frac (364002783449696641687350462906154687120912501785943861932123465255) (2111781595740962233163025244880825364664848749434266140808537371859295133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2111781595740962233163025244880825364664848749434266140808537371859295133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10558907978704811165815126224404126823324243747171330704042686859296475665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2111781595740962233163025244880825364664848749434266140808537371859295133 + (364002783449696641687350462906154687120912501785943861932123465255 : Int) * 5) * (10558907978704811165815126224404126823324243747171330704042686859296475665 : Int) = (2111783415754879481646233681633139895438284353996775070527847032476621408 : Int) * 5 * 2111781595740962233163025244880825364664848749434266140808537371859295133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH3)) = N3.frac (2111783415754879481646233681633139895438284353996775070527847032476621408) (10558907978704811165815126224404126823324243747171330704042686859296475665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10558907978704811165815126224404126823324243747171330704042686859296475665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10558907978704811165815126224404126823324243747171330704042686859296475665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2111783415754879481646233681633139895438284353996775070527847032476621408 : Int) * 10558907978704811165815126224404126823324243747171330704042686859296475665 = (2111783415754879481646233681633139895438284353996775070527847032476621408 : Int) * 10558907978704811165815126224404126823324243747171330704042686859296475665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH3)) = q11EdgeS005G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 2 3 q11EdgeS005G009082F04LogH3 q11EdgeS005G009082F04LogH2 q11EdgeS005G009082F04LogH3_exact hBridge32
theorem q11EdgeS005G009082F04LogH1_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 1 5 = q11EdgeS005G009082F04LogH1 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH1 = N3.frac (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329) (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955) := by simp only [q11EdgeS005G009082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH2 = N3.frac (2111783415754879481646233681633139895438284353996775070527847032476621408) (10558907978704811165815126224404126823324243747171330704042686859296475665) := by simp only [q11EdgeS005G009082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10558907978704811165815126224404126823324243747171330704042686859296475665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (2111783415754879481646233681633139895438284353996775070527847032476621408 : Int) * (3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985 : Int) = (768402560194430652283810334491875004068807342079886346104551156060750060594156873123556448 : Int) * 301568580554651789449009 * 10558907978704811165815126224404126823324243747171330704042686859296475665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH2) = N3.frac (768402560194430652283810334491875004068807342079886346104551156060750060594156873123556448) (3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985 + (768402560194430652283810334491875004068807342079886346104551156060750060594156873123556448 : Int) * 3) * (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 : Int) = (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329 : Int) * 3 * 3184234891345197347459054286651117832627851478841488519383190960724255792265689992993065926865985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH2)) = N3.frac (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329) (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329 : Int) * 9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 = (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329 : Int) * 9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH2)) = q11EdgeS005G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 1 4 q11EdgeS005G009082F04LogH2 q11EdgeS005G009082F04LogH1 q11EdgeS005G009082F04LogH2_exact hBridge32
theorem q11EdgeS005G009082F04LogH0_exact : hsum (q11EdgeS005G009082F04LogY ^ 2) 0 6 = q11EdgeS005G009082F04LogH0 := by
  have hBridge1 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge8 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F04LogH0 = N3.frac (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148) (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865) := by simp only [q11EdgeS005G009082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F04LogH1 = N3.frac (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329) (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955) := by simp only [q11EdgeS005G009082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (363864283837912881 : Int) * (3184237196552877930751011138082121308252863685263514759042229274377723974515871775463685297535329 : Int) * (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) = (386210062364585454336741845026721100439976435841597516959415805859385312371835377802798514310231937429758907224283 : Int) * 301568580554651789449009 * 9552704674035592042377162859953353497883554436524465558149572882172767376797069978979197780597955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH1) = N3.frac (386210062364585454336741845026721100439976435841597516959415805859385312371835377802798514310231937429758907224283) (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 + (386210062364585454336741845026721100439976435841597516959415805859385312371835377802798514310231937429758907224283 : Int) * 1) * (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) = (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148 : Int) * 1 * 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH1)) = N3.frac (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148) (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148 : Int) * 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 = (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148 : Int) * 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F04LogY ^ 2) * q11EdgeS005G009082F04LogH1)) = q11EdgeS005G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 0 5 q11EdgeS005G009082F04LogH1 q11EdgeS005G009082F04LogH0 q11EdgeS005G009082F04LogH1_exact hBridge32
theorem q11EdgeS005G009082F04LogP0_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F04LogP0 := by
  have hBridge1 : q11EdgeS005G009082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082F04LogP1_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F04LogP1 := by
  have hBridge1 : q11EdgeS005G009082F04LogP1 = N3.frac (363864283837912881) (301568580554651789449009) := by simp only [q11EdgeS005G009082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (363864283837912881 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 1 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP0 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (363864283837912881 : Int) * 301568580554651789449009 = (363864283837912881 : Int) * 301568580554651789449009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP0 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 0 q11EdgeS005G009082F04LogP0 q11EdgeS005G009082F04LogP1 q11EdgeS005G009082F04LogP0_exact hBridge19
theorem q11EdgeS005G009082F04LogP2_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F04LogP2 := by
  have hBridge1 : q11EdgeS005G009082F04LogP2 = N3.frac (132397217052877229025156642145720161) (90943608777747505384831860613427811455811082081) := by simp only [q11EdgeS005G009082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP1 = N3.frac (363864283837912881) (301568580554651789449009) := by simp only [q11EdgeS005G009082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (90943608777747505384831860613427811455811082081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (363864283837912881 : Int) * (363864283837912881 : Int) * (90943608777747505384831860613427811455811082081 : Int) = (132397217052877229025156642145720161 : Int) * 301568580554651789449009 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP1 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (132397217052877229025156642145720161) (90943608777747505384831860613427811455811082081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90943608777747505384831860613427811455811082081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (90943608777747505384831860613427811455811082081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132397217052877229025156642145720161 : Int) * 90943608777747505384831860613427811455811082081 = (132397217052877229025156642145720161 : Int) * 90943608777747505384831860613427811455811082081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP1 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 1 q11EdgeS005G009082F04LogP1 q11EdgeS005G009082F04LogP2 q11EdgeS005G009082F04LogP1_exact hBridge19
theorem q11EdgeS005G009082F04LogP3_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F04LogP3 := by
  have hBridge1 : q11EdgeS005G009082F04LogP3 = N3.frac (48174618565077879603424098868805871397515964923293841) (27425735009622886144974353829621108632011022719925534296214771063107729) := by simp only [q11EdgeS005G009082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP2 = N3.frac (132397217052877229025156642145720161) (90943608777747505384831860613427811455811082081) := by simp only [q11EdgeS005G009082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (90943608777747505384831860613427811455811082081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27425735009622886144974353829621108632011022719925534296214771063107729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132397217052877229025156642145720161 : Int) * (363864283837912881 : Int) * (27425735009622886144974353829621108632011022719925534296214771063107729 : Int) = (48174618565077879603424098868805871397515964923293841 : Int) * 90943608777747505384831860613427811455811082081 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP2 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (48174618565077879603424098868805871397515964923293841) (27425735009622886144974353829621108632011022719925534296214771063107729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27425735009622886144974353829621108632011022719925534296214771063107729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27425735009622886144974353829621108632011022719925534296214771063107729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48174618565077879603424098868805871397515964923293841 : Int) * 27425735009622886144974353829621108632011022719925534296214771063107729 = (48174618565077879603424098868805871397515964923293841 : Int) * 27425735009622886144974353829621108632011022719925534296214771063107729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP2 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 2 q11EdgeS005G009082F04LogP2 q11EdgeS005G009082F04LogP3 q11EdgeS005G009082F04LogP2_exact hBridge19
theorem q11EdgeS005G009082F04LogP4_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F04LogP4 := by
  have hBridge1 : q11EdgeS005G009082F04LogP4 = N3.frac (17529023083346684934000726167695383610237323290275561866153089321865921) (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561) := by simp only [q11EdgeS005G009082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP3 = N3.frac (48174618565077879603424098868805871397515964923293841) (27425735009622886144974353829621108632011022719925534296214771063107729) := by simp only [q11EdgeS005G009082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (27425735009622886144974353829621108632011022719925534296214771063107729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48174618565077879603424098868805871397515964923293841 : Int) * (363864283837912881 : Int) * (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 : Int) = (17529023083346684934000726167695383610237323290275561866153089321865921 : Int) * 27425735009622886144974353829621108632011022719925534296214771063107729 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP3 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (17529023083346684934000726167695383610237323290275561866153089321865921) (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17529023083346684934000726167695383610237323290275561866153089321865921 : Int) * 8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 = (17529023083346684934000726167695383610237323290275561866153089321865921 : Int) * 8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP3 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 3 q11EdgeS005G009082F04LogP3 q11EdgeS005G009082F04LogP4 q11EdgeS005G009082F04LogP3_exact hBridge19
theorem q11EdgeS005G009082F04LogP5_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F04LogP5 := by
  have hBridge1 : q11EdgeS005G009082F04LogP5 = N3.frac (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401) (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049) := by simp only [q11EdgeS005G009082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP4 = N3.frac (17529023083346684934000726167695383610237323290275561866153089321865921) (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561) := by simp only [q11EdgeS005G009082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17529023083346684934000726167695383610237323290275561866153089321865921 : Int) * (363864283837912881 : Int) * (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 : Int) = (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401 : Int) * 8270739977519993110283257887405500863968445399588281868527768729153911148742051929852119290561 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP4 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401) (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401 : Int) * 2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 = (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401 : Int) * 2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP4 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 4 q11EdgeS005G009082F04LogP4 q11EdgeS005G009082F04LogP5 q11EdgeS005G009082F04LogP4_exact hBridge19
theorem q11EdgeS005G009082F04LogP6_exact : (q11EdgeS005G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F04LogP6 := by
  have hBridge1 : q11EdgeS005G009082F04LogP6 = N3.frac (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281) (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441) := by simp only [q11EdgeS005G009082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F04LogP5 = N3.frac (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401) (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049) := by simp only [q11EdgeS005G009082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge10 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge9.trans hBridge8
  have hInt11 : (2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6378185430600184986819600443335661839014683110109454842733131141497771027534653160828401 : Int) * (363864283837912881 : Int) * (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 : Int) = (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281 : Int) * 2494195315157316972476826127331234650188734207368571165591734008458274161881567571077255917853988638302039694164504049 * 301568580554651789449009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F04LogP5 * (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281) (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281 : Int) * 752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 = (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281 : Int) * 752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F04LogP5 * (q11EdgeS005G009082F04LogY ^ 2)) = q11EdgeS005G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04LogY ^ 2) 5 q11EdgeS005G009082F04LogP5 q11EdgeS005G009082F04LogP6 q11EdgeS005G009082F04LogP5_exact hBridge19
def q11EdgeS005G009082F04LogPositive : QI := ⟨((476025178253 : Rat) / 137438953472), ((1904100713013 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082F04LogPositive_exact : logPos q11EdgeS005G009082F04LogArgument q11EdgeS005G009082F04LogK = q11EdgeS005G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082F04LogArgument q11EdgeS005G009082F04LogK q11EdgeS005G009082F04LogDown q11EdgeS005G009082F04LogUp q11EdgeS005G009082F04LogY q11EdgeS005G009082F04LogH0 q11EdgeS005G009082F04LogP6 q11EdgeS005G009082F04LogPositive
    q11EdgeS005G009082F04LogDown_exact q11EdgeS005G009082F04LogUp_exact q11EdgeS005G009082F04LogY_exact q11EdgeS005G009082F04LogH0_exact q11EdgeS005G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04LogDown = N3.frac (274274695303) (274877906944) := by simp only [q11EdgeS005G009082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F04LogUp = N3.frac (1097098781213) (1099511627776) := by simp only [q11EdgeS005G009082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F04LogY = N3.frac (-603211641) (549152602247) := by simp only [q11EdgeS005G009082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082F04LogH0 = N3.frac (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148) (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865) := by simp only [q11EdgeS005G009082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F04LogP6 = N3.frac (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281) (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441) := by simp only [q11EdgeS005G009082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (274274695303 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (549152602247 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-603211641 : Int) * 1 < (0 : Int) * 549152602247 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082F04LogY) = N3.frac (603211641) (549152602247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-603211641) (549152602247))
  have hInt18 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-603211641 : Int) * (960265582545629398989032395764370367043763109813335740350334552672241411709715886700121331172299935978222712012241283148 : Int) * (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) = (-579243377843170067142017972451187298436240664285765455620675220416423677105574335660150263075547498125618662376374476495650725868 : Int) * 549152602247 * 960265196335567034403578059022525340322662669836899898752817593256435552324403514864743528373785625746285282253334058865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0) = N3.frac (-579243377843170067142017972451187298436240664285765455620675220416423677105574335660150263075547498125618662376374476495650725868) (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-579243377843170067142017972451187298436240664285765455620675220416423677105574335660150263075547498125618662376374476495650725868 : Int) * (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) = (-1158486755686340134284035944902374596872481328571530911241350440832847354211148671320300526151094996251237324752748952991301451736 : Int) * 1 * 527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) = N3.frac (-1158486755686340134284035944902374596872481328571530911241350440832847354211148671320300526151094996251237324752748952991301451736) (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (413056629484808832609463379100811185892690729105858415686692945397424247149064386872150407173489475449071964975667947684489049677514892111225196077229927 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (603211641 : Int) * (2320793873890746299602904927099771158127800757902738163965822055759977829955285806778401373226964828533281 : Int) * (413056629484808832609463379100811185892690729105858415686692945397424247149064386872150407173489475449071964975667947684489049677514892111225196077229927 : Int) = (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 549152602247 * 752170940818054450787076357613986732165271623826406497845512421754095010144016251727745420018489426559259163112425595673895992112703459537441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) = N3.frac (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121) (413056629484808832609463379100811185892690729105858415686692945397424247149064386872150407173489475449071964975667947684489049677514892111225196077229927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (549152602247 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-603211641 : Int) * (-603211641 : Int) * (301568580554651789449009 : Int) = (363864283837912881 : Int) * 549152602247 * 549152602247 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) = N3.frac (363864283837912881) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082F04LogY ^ 2) = (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogY) := pow_two q11EdgeS005G009082F04LogY
  have hBridge39 : (q11EdgeS005G009082F04LogY ^ 2) = N3.frac (363864283837912881) (301568580554651789449009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 301568580554651789449009 - (363864283837912881 : Int) * 1) * (301568580554651789449009 : Int) = (301568216690367951536128 : Int) * 1 * 301568580554651789449009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2)) = N3.frac (301568216690367951536128) (301568580554651789449009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (413056629484808832609463379100811185892690729105858415686692945397424247149064386872150407173489475449071964975667947684489049677514892111225196077229927 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (301568580554651789449009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (413056131102137814417663070665868129475541109160199682210176401709564220019323159696871376722520334713752126589621161169951522925644950484116478239965184 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (301568216690367951536128 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 301568580554651789449009 * (413056131102137814417663070665868129475541109160199682210176401709564220019323159696871376722520334713752126589621161169951522925644950484116478239965184 : Int) = (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 413056629484808832609463379100811185892690729105858415686692945397424247149064386872150407173489475449071964975667947684489049677514892111225196077229927 * (301568216690367951536128 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))) = N3.frac (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121) (413056131102137814417663070665868129475541109160199682210176401709564220019323159696871376722520334713752126589621161169951522925644950484116478239965184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (413056131102137814417663070665868129475541109160199682210176401709564220019323159696871376722520334713752126589621161169951522925644950484116478239965184 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * (206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 : Int) = (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 1 * 413056131102137814417663070665868129475541109160199682210176401709564220019323159696871376722520334713752126589621161169951522925644950484116478239965184 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2)))) = N3.frac (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121) (206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G009082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G009082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1097098781213 : Int) * 274877906944 - (274274695303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1097098781212 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (274274695303 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (1097098781212 : Int) = (1 : Int) * 1099511627776 * (274274695303 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) / q11EdgeS005G009082F04LogDown) = N3.frac (1) (1097098781212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1158486755686340134284035944902374596872481328571530911241350440832847354211148671320300526151094996251237324752748952991301451736 : Int) * 206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 - (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655) * (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) = (-24954484640838541305010755837958879516180875052692029745086856099643752884780656679697500213176862335491604896270136668902668796211680417759864292706527 : Int) * 527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 * 206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) = N3.frac (-24954484640838541305010755837958879516180875052692029745086856099643752884780656679697500213176862335491604896270136668902668796211680417759864292706527) (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-24954484640838541305010755837958879516180875052692029745086856099643752884780656679697500213176862335491604896270136668902668796211680417759864292706527 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560) * (216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000 : Int) = (750398459620389578242912499509821380932237206089497738484000591749759090364693344130619678900091840059937149268607214132184526602838832681496343395713260931252121408477 : Int) * 11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogK : Rat) * L2.lo)) = N3.frac (750398459620389578242912499509821380932237206089497738484000591749759090364693344130619678900091840059937149268607214132184526602838832681496343395713260931252121408477) (216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1158486755686340134284035944902374596872481328571530911241350440832847354211148671320300526151094996251237324752748952991301451736 : Int) * 206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 + (1399929881092384130098145929442838331018741182895554406279150590168969728930946908130808415700890919668844055124121 : Int) * 527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655) * (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) = (-24954484640838541305010755837958879362188588132529775434290803860931536472719126561186515522470297416904934713865976774513743069113679254187018229053217 : Int) * 527332131414903005583033466720013147827689483768898174463360611160095182338592919710047254840716856477095804143055286317509429269655 * 206528065551068907208831535332934064737770554580099841105088200854782110009661579848435688361260167356876063294810580584975761462822475242058239119982592 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) = N3.frac (-24954484640838541305010755837958879362188588132529775434290803860931536472719126561186515522470297416904934713865976774513743069113679254187018229053217) (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1097098781212 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-24954484640838541305010755837958879362188588132529775434290803860931536472719126561186515522470297416904934713865976774513743069113679254187018229053217 : Int) * 1097098781212 + (1 : Int) * 11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560) * (1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080 : Int) = (-3564926375783547201250037697020258421840191213310007249123639420933575463327430208566946535006413582231835350787350313516171452156733430836647737079191 : Int) * 11359043605308789896485734443311373560577380501905491260779851047013016050531386891663962859869309204628183481214581932173666880455236138313203151599042560 * 1097098781212 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) / q11EdgeS005G009082F04LogDown)) = N3.frac (-3564926375783547201250037697020258421840191213310007249123639420933575463327430208566946535006413582231835350787350313516171452156733430836647737079191) (1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3564926375783547201250037697020258421840191213310007249123639420933575463327430208566946535006413582231835350787350313516171452156733430836647737079191 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080) * (30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000 : Int) = (107199779945798151372460137951131232770281672448842560572580823918458136361960880555316998552153243925510464759047533140975152409123295503219623983003343269903992894469 : Int) * 1622720515044112842355104920473053365796768643129355894397121578144716578647340984523423265695615600661169068744940276024809554350748019759029021657006080 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) / q11EdgeS005G009082F04LogDown)) + ((q11EdgeS005G009082F04LogK : Rat) * L2.hi)) = N3.frac (107199779945798151372460137951131232770281672448842560572580823918458136361960880555316998552153243925510464759047533140975152409123295503219623983003343269903992894469) (30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3808201426024 : Int) * 216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000 ≤ (750398459620389578242912499509821380932237206089497738484000591749759090364693344130619678900091840059937149268607214132184526602838832681496343395713260931252121408477 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (750398459620389578242912499509821380932237206089497738484000591749759090364693344130619678900091840059937149268607214132184526602838832681496343395713260931252121408477 : Int) * 1099511627776 < ((3808201426024 : Int)+1) * 216656562906432912759508789888598891459987268484220338073346157970676728258731592019347436139475044338763875603000296252702081307511065260185301811200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogK : Rat) * L2.lo))) = N3.frac (3808201426024) 1099511627776 := root129_rdn_cert (3808201426024 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3808201426026 : Int)-1) * 30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000 < (107199779945798151372460137951131232770281672448842560572580823918458136361960880555316998552153243925510464759047533140975152409123295503219623983003343269903992894469 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (107199779945798151372460137951131232770281672448842560572580823918458136361960880555316998552153243925510464759047533140975152409123295503219623983003343269903992894469 : Int) * 1099511627776 ≤ (3808201426026 : Int) * 30950937558061844679929827126942698779998181212031476867620879710096675465533084574192490877067863476966267943285756607528868758215866465740757401600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) / q11EdgeS005G009082F04LogDown)) + ((q11EdgeS005G009082F04LogK : Rat) * L2.hi))) = N3.frac (3808201426026) 1099511627776 := root129_rup_cert (3808201426026 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082F04LogPositive.lo = N3.frac (476025178253) (137438953472) := by simp only [q11EdgeS005G009082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082F04LogPositive.hi = N3.frac (1904100713013) (549755813888) := by simp only [q11EdgeS005G009082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3808201426024 : Int) * 137438953472 = (476025178253 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogK : Rat) * L2.lo))) = q11EdgeS005G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3808201426026 : Int) * 549755813888 = (1904100713013 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082F04LogY * q11EdgeS005G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F04LogY) * q11EdgeS005G009082F04LogP6) / ((1 : Rat) - (q11EdgeS005G009082F04LogY ^ 2))))) + ((q11EdgeS005G009082F04LogUp - q11EdgeS005G009082F04LogDown) / q11EdgeS005G009082F04LogDown)) + ((q11EdgeS005G009082F04LogK : Rat) * L2.hi))) = q11EdgeS005G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082F04LogValue : QI := ⟨((476025178253 : Rat) / 137438953472), ((1904100713013 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082F04LogValue_exact : logI q11EdgeS005G009082F04LogArgument = q11EdgeS005G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082F04LogArgument q11EdgeS005G009082F04LogK q11EdgeS005G009082F04LogPositive q11EdgeS005G009082F04LogValue q11EdgeS005G009082F04LogK_exact q11EdgeS005G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04LogArgument = N3.frac (908250444052453122003943612546111306015321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (908250444052453122003943612546111306015321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F04LogPositive.lo = N3.frac (476025178253) (137438953472) := by simp only [q11EdgeS005G009082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082F04LogPositive.hi = N3.frac (1904100713013) (549755813888) := by simp only [q11EdgeS005G009082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082F04LogValue.lo = N3.frac (476025178253) (137438953472) := by simp only [q11EdgeS005G009082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082F04LogValue.hi = N3.frac (1904100713013) (549755813888) := by simp only [q11EdgeS005G009082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (476025178253 : Int) * 137438953472 = (476025178253 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F04LogPositive.lo = q11EdgeS005G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1904100713013 : Int) * 549755813888 = (1904100713013 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082F04LogPositive.hi = q11EdgeS005G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082F04AtanMagnitude : Rat := ((933359431873183517861 : Rat) / 192589239018750000000)
def q11EdgeS005G009082F04AtanReduced : Rat := ((192589239018750000000 : Rat) / 933359431873183517861)
def q11EdgeS005G009082F04AtanRatio : Rat := ((-163002475798183517861 : Rat) / 3926026966511484071444)
def q11EdgeS005G009082F04AtanDown : Rat := ((-11412499139 : Rat) / 274877906944)
def q11EdgeS005G009082F04AtanUp : Rat := ((-45649996555 : Rat) / 1099511627776)
def q11EdgeS005G009082F04AtanIndex : Nat := 1
theorem q11EdgeS005G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082F04AtanArgument = q11EdgeS005G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082F04AtanArgument = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (933359431873183517861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082F04AtanMagnitude = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (933359431873183517861 : Int) * 192589239018750000000 = (933359431873183517861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F04AtanArgument = q11EdgeS005G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082F04AtanMagnitude = q11EdgeS005G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G009082F04AtanMagnitude = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 192589239018750000000 < (933359431873183517861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 192589239018750000000 * (933359431873183517861 : Int) = (192589239018750000000 : Int) * 1 * (933359431873183517861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G009082F04AtanMagnitude) = N3.frac (192589239018750000000) (933359431873183517861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G009082F04AtanReduced = N3.frac (192589239018750000000) (933359431873183517861) := by simp only [q11EdgeS005G009082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (192589239018750000000 : Int) * 933359431873183517861 = (192589239018750000000 : Int) * 933359431873183517861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G009082F04AtanMagnitude) = q11EdgeS005G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G009082F04AtanIndex_exact : atIdx q11EdgeS005G009082F04AtanReduced = q11EdgeS005G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G009082F04AtanReduced = N3.frac (192589239018750000000) (933359431873183517861) := by simp only [q11EdgeS005G009082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (933359431873183517861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 933359431873183517861 ≤ (192589239018750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (933359431873183517861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (192589239018750000000 : Int) * 8 < (3 : Int) * 933359431873183517861 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082F04AtanIndex]
theorem q11EdgeS005G009082F04AtanRatio_exact : (q11EdgeS005G009082F04AtanReduced - (q11EdgeS005G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082F04AtanReduced * ((q11EdgeS005G009082F04AtanIndex : Rat) / 4)) = q11EdgeS005G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G009082F04AtanReduced = N3.frac (192589239018750000000) (933359431873183517861) := by simp only [q11EdgeS005G009082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3733437727492734071444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((192589239018750000000 : Int) * 4 - (1 : Int) * 933359431873183517861) * (3733437727492734071444 : Int) = (-163002475798183517861 : Int) * 933359431873183517861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082F04AtanReduced - ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-163002475798183517861) (3733437727492734071444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (192589239018750000000 : Int) * (1 : Int) * (933359431873183517861 : Int) = (48147309754687500000 : Int) * 933359431873183517861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F04AtanReduced * ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (48147309754687500000) (933359431873183517861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 933359431873183517861 + (48147309754687500000 : Int) * 1) * (933359431873183517861 : Int) = (981506741627871017861 : Int) * 1 * 933359431873183517861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082F04AtanReduced * ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (981506741627871017861) (933359431873183517861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3733437727492734071444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (933359431873183517861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3926026966511484071444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (981506741627871017861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-163002475798183517861 : Int) * 933359431873183517861 * (3926026966511484071444 : Int) = (-163002475798183517861 : Int) * 3733437727492734071444 * (981506741627871017861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082F04AtanReduced - ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F04AtanReduced * ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-163002475798183517861) (3926026966511484071444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082F04AtanRatio = N3.frac (-163002475798183517861) (3926026966511484071444) := by simp only [q11EdgeS005G009082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3926026966511484071444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3926026966511484071444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-163002475798183517861 : Int) * 3926026966511484071444 = (-163002475798183517861 : Int) * 3926026966511484071444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082F04AtanReduced - ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F04AtanReduced * ((q11EdgeS005G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082F04AtanDown_exact : rdn q11EdgeS005G009082F04AtanRatio = q11EdgeS005G009082F04AtanDown := by
  have hBridge1 : q11EdgeS005G009082F04AtanRatio = N3.frac (-163002475798183517861) (3926026966511484071444) := by simp only [q11EdgeS005G009082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3926026966511484071444 : Nat) := by decide +kernel
  have hInt3 : (-45649996556 : Int) * 3926026966511484071444 ≤ (-163002475798183517861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-163002475798183517861 : Int) * 1099511627776 < ((-45649996556 : Int)+1) * 3926026966511484071444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082F04AtanRatio) = N3.frac (-45649996556) 1099511627776 := root129_rdn_cert (-45649996556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45649996556 : Int) * 274877906944 = (-11412499139 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082F04AtanRatio) = q11EdgeS005G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082F04AtanUp_exact : rup q11EdgeS005G009082F04AtanRatio = q11EdgeS005G009082F04AtanUp := by
  have hBridge1 : q11EdgeS005G009082F04AtanRatio = N3.frac (-163002475798183517861) (3926026966511484071444) := by simp only [q11EdgeS005G009082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3926026966511484071444 : Nat) := by decide +kernel
  have hInt3 : ((-45649996555 : Int)-1) * 3926026966511484071444 < (-163002475798183517861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-163002475798183517861 : Int) * 1099511627776 ≤ (-45649996555 : Int) * 3926026966511484071444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082F04AtanRatio) = N3.frac (-45649996555) 1099511627776 := root129_rup_cert (-45649996555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F04AtanUp = N3.frac (-45649996555) (1099511627776) := by simp only [q11EdgeS005G009082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45649996555 : Int) * 1099511627776 = (-45649996555 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082F04AtanRatio) = q11EdgeS005G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082F04AtanH0 : Rat := ((8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G009082F04AtanH1 : Rat := ((37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G009082F04AtanH2 : Rat := ((298564315122452804696972372133640585922324675592578566336342114762731133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G009082F04AtanH3 : Rat := ((564433394620968584214018540127674697207504104175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G009082F04AtanH4 : Rat := ((829964294755678475938607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F04AtanP1 : Rat := ((130245136597675741321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G009082F04AtanP2 : Rat := ((16963795607347212781725221075606906825041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G009082F04AtanP3 : Rat := ((2209451876093989443215908567183235929652764277220154121219161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G009082F04AtanP4 : Rat := ((287770361407852591771769667042761887729506183161339170963572477772431346984651681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G009082F04AtanP5 : Rat := ((37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G009082F04AtanP6 : Rat := ((4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G009082F04AtanH6_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 6 0 = q11EdgeS005G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082F04AtanH5_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 5 1 = q11EdgeS005G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-130245136597675741321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH6)) = q11EdgeS005G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 5 0 q11EdgeS005G009082F04AtanH6 q11EdgeS005G009082F04AtanH5 q11EdgeS005G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_899f0ebbd5d4cc3d : q11EdgeS005G009082F04AtanH4 = N3.frac (829964294755678475938607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanH4_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 4 2 = q11EdgeS005G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH4 = N3.frac (829964294755678475938607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_899f0ebbd5d4cc3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-130245136597675741321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-130245136597675741321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH5) = N3.frac (-130245136597675741321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-130245136597675741321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829964294755678475938607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH5)) = N3.frac (829964294755678475938607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829964294755678475938607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829964294755678475938607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH5)) = q11EdgeS005G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 4 1 q11EdgeS005G009082F04AtanH5 q11EdgeS005G009082F04AtanH4 q11EdgeS005G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0863123d27214c65 : q11EdgeS005G009082F04AtanH3 = N3.frac (564433394620968584214018540127674697207504104175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanH3_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 3 3 = q11EdgeS005G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH3 = N3.frac (564433394620968584214018540127674697207504104175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0863123d27214c65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH4 = N3.frac (829964294755678475938607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_899f0ebbd5d4cc3d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-130245136597675741321 : Int) * (829964294755678475938607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-108098812941646955008957682046482400009079847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH4) = N3.frac (-108098812941646955008957682046482400009079847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-108098812941646955008957682046482400009079847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564433394620968584214018540127674697207504104175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH4)) = N3.frac (564433394620968584214018540127674697207504104175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564433394620968584214018540127674697207504104175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564433394620968584214018540127674697207504104175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH4)) = q11EdgeS005G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 3 2 q11EdgeS005G009082F04AtanH4 q11EdgeS005G009082F04AtanH3 q11EdgeS005G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62c9667d28594c52 : q11EdgeS005G009082F04AtanH2 = N3.frac (298564315122452804696972372133640585922324675592578566336342114762731133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanH2_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 2 4 = q11EdgeS005G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH2 = N3.frac (298564315122452804696972372133640585922324675592578566336342114762731133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_62c9667d28594c52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH3 = N3.frac (564433394620968584214018540127674697207504104175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0863123d27214c65
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-130245136597675741321 : Int) * (564433394620968584214018540127674697207504104175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-73514704582697869259098230246615797392796352910260266826943136115175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH3) = N3.frac (-73514704582697869259098230246615797392796352910260266826943136115175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-73514704582697869259098230246615797392796352910260266826943136115175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298564315122452804696972372133640585922324675592578566336342114762731133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH3)) = N3.frac (298564315122452804696972372133640585922324675592578566336342114762731133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298564315122452804696972372133640585922324675592578566336342114762731133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298564315122452804696972372133640585922324675592578566336342114762731133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH3)) = q11EdgeS005G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 2 3 q11EdgeS005G009082F04AtanH3 q11EdgeS005G009082F04AtanH2 q11EdgeS005G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a37996b677e6fd2 : q11EdgeS005G009082F04AtanH1 = N3.frac (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanH1_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 1 5 = q11EdgeS005G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH1 = N3.frac (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8a37996b677e6fd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH2 = N3.frac (298564315122452804696972372133640585922324675592578566336342114762731133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_62c9667d28594c52
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-130245136597675741321 : Int) * (298564315122452804696972372133640585922324675592578566336342114762731133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-38886550006315370574147236335887221567802382482409472971607130080808172613307275938381246693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH2) = N3.frac (-38886550006315370574147236335887221567802382482409472971607130080808172613307275938381246693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-38886550006315370574147236335887221567802382482409472971607130080808172613307275938381246693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH2)) = N3.frac (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH2)) = q11EdgeS005G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 1 4 q11EdgeS005G009082F04AtanH2 q11EdgeS005G009082F04AtanH1 q11EdgeS005G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a1e92693b1d050e : q11EdgeS005G009082F04AtanH0 = N3.frac (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanH0_exact : hsum (-q11EdgeS005G009082F04AtanDown ^ 2) 0 6 = q11EdgeS005G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge8 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (-130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F04AtanH0 = N3.frac (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a1e92693b1d050e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F04AtanH1 = N3.frac (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8a37996b677e6fd2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-130245136597675741321 : Int) * (37605538292654987503666729085469421194663333532464092438784268373988158247013155054330802261787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4897938471755974625331195933954123899221417031946343452838582777194444945687737727399450010711835691410208735200627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH1) = N3.frac (-4897938471755974625331195933954123899221417031946343452838582777194444945687737727399450010711835691410208735200627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4897938471755974625331195933954123899221417031946343452838582777194444945687737727399450010711835691410208735200627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH1)) = N3.frac (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F04AtanDown ^ 2)) * q11EdgeS005G009082F04AtanH1)) = q11EdgeS005G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F04AtanDown ^ 2) 0 5 q11EdgeS005G009082F04AtanH1 q11EdgeS005G009082F04AtanH0 q11EdgeS005G009082F04AtanH1_exact hBridge33
theorem q11EdgeS005G009082F04AtanP0_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3237328db55a75d5 : q11EdgeS005G009082F04AtanP1 = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP1_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP1 = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3237328db55a75d5
  have hBridge2 : q11EdgeS005G009082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP0 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130245136597675741321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (130245136597675741321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP0 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 0 q11EdgeS005G009082F04AtanP0 q11EdgeS005G009082F04AtanP1 q11EdgeS005G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15693575301f6b1f : q11EdgeS005G009082F04AtanP2 = N3.frac (16963795607347212781725221075606906825041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP2_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP2 = N3.frac (16963795607347212781725221075606906825041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_15693575301f6b1f
  have hBridge2 : q11EdgeS005G009082F04AtanP1 = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3237328db55a75d5
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130245136597675741321 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (16963795607347212781725221075606906825041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP1 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (16963795607347212781725221075606906825041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16963795607347212781725221075606906825041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (16963795607347212781725221075606906825041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP1 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 1 q11EdgeS005G009082F04AtanP1 q11EdgeS005G009082F04AtanP2 q11EdgeS005G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc978caaf5faad71 : q11EdgeS005G009082F04AtanP3 = N3.frac (2209451876093989443215908567183235929652764277220154121219161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP3_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP3 = N3.frac (2209451876093989443215908567183235929652764277220154121219161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc978caaf5faad71
  have hBridge2 : q11EdgeS005G009082F04AtanP2 = N3.frac (16963795607347212781725221075606906825041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_15693575301f6b1f
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16963795607347212781725221075606906825041 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2209451876093989443215908567183235929652764277220154121219161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP2 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (2209451876093989443215908567183235929652764277220154121219161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2209451876093989443215908567183235929652764277220154121219161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2209451876093989443215908567183235929652764277220154121219161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP2 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 2 q11EdgeS005G009082F04AtanP2 q11EdgeS005G009082F04AtanP3 q11EdgeS005G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_16c8f9618c0b0cf9 : q11EdgeS005G009082F04AtanP4 = N3.frac (287770361407852591771769667042761887729506183161339170963572477772431346984651681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP4_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP4 = N3.frac (287770361407852591771769667042761887729506183161339170963572477772431346984651681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16c8f9618c0b0cf9
  have hBridge2 : q11EdgeS005G009082F04AtanP3 = N3.frac (2209451876093989443215908567183235929652764277220154121219161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc978caaf5faad71
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2209451876093989443215908567183235929652764277220154121219161 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (287770361407852591771769667042761887729506183161339170963572477772431346984651681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP3 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (287770361407852591771769667042761887729506183161339170963572477772431346984651681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287770361407852591771769667042761887729506183161339170963572477772431346984651681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (287770361407852591771769667042761887729506183161339170963572477772431346984651681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP3 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 3 q11EdgeS005G009082F04AtanP3 q11EdgeS005G009082F04AtanP4 q11EdgeS005G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c175283239a63be1 : q11EdgeS005G009082F04AtanP5 = N3.frac (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP5_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP5 = N3.frac (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c175283239a63be1
  have hBridge2 : q11EdgeS005G009082F04AtanP4 = N3.frac (287770361407852591771769667042761887729506183161339170963572477772431346984651681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16c8f9618c0b0cf9
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287770361407852591771769667042761887729506183161339170963572477772431346984651681 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP4 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP4 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 4 q11EdgeS005G009082F04AtanP4 q11EdgeS005G009082F04AtanP5 q11EdgeS005G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dba06ec4cd4023ae : q11EdgeS005G009082F04AtanP6 = N3.frac (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanP6_exact : (q11EdgeS005G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G009082F04AtanP6 = N3.frac (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dba06ec4cd4023ae
  have hBridge2 : q11EdgeS005G009082F04AtanP5 = N3.frac (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c175283239a63be1
  have hBridge3 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11412499139 : Int) * (-11412499139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (130245136597675741321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F04AtanDown ^ 2) = (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanDown) := pow_two q11EdgeS005G009082F04AtanDown
  have hBridge10 : (q11EdgeS005G009082F04AtanDown ^ 2) = N3.frac (130245136597675741321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37480690030328276367917008262542860472790317094707511810484344766096036377829848150103887450643810601 : Int) * (130245136597675741321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F04AtanP5 * (q11EdgeS005G009082F04AtanDown ^ 2)) = N3.frac (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F04AtanP5 * (q11EdgeS005G009082F04AtanDown ^ 2)) = q11EdgeS005G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F04AtanDown ^ 2) 5 q11EdgeS005G009082F04AtanP5 q11EdgeS005G009082F04AtanP6 q11EdgeS005G009082F04AtanP5_exact hBridge19
def q11EdgeS005G009082F04AtanSeries : QI := ⟨((-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011 : Rat) / (45045 * 2 ^ 494)), ((-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G009082F04AtanShifted : QI := ⟨((44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082F04AtanPositive : QI := ⟨((300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082F04AtanValue : QI := ⟨((375843932745 : Rat) / 274877906944), ((751687865491 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_437c8f304f8a1d09 : q11EdgeS005G009082F04AtanSeries.lo = N3.frac (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_751e2b2af6e8bcb4 : q11EdgeS005G009082F04AtanSeries.hi = N3.frac (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanSeries_exact : atser q11EdgeS005G009082F04AtanRatio = q11EdgeS005G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082F04AtanRatio q11EdgeS005G009082F04AtanDown q11EdgeS005G009082F04AtanUp q11EdgeS005G009082F04AtanH0 q11EdgeS005G009082F04AtanP6 q11EdgeS005G009082F04AtanSeries
    q11EdgeS005G009082F04AtanDown_exact q11EdgeS005G009082F04AtanUp_exact q11EdgeS005G009082F04AtanH0_exact q11EdgeS005G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04AtanDown = N3.frac (-11412499139) (274877906944) := by simp only [q11EdgeS005G009082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F04AtanUp = N3.frac (-45649996555) (1099511627776) := by simp only [q11EdgeS005G009082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F04AtanH0 = N3.frac (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a1e92693b1d050e
  have hBridge7 : q11EdgeS005G009082F04AtanP6 = N3.frac (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dba06ec4cd4023ae
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11412499139 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11412499139 : Int) * (8528099028434923429783848425753397240763359618728226950574713707579769676194176935307002585812802707770775165415619213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-97326922819320300159939097115017151436536817351483258348430515742925619203384353071004825711259384517610840184668336845514357607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) = N3.frac (-97326922819320300159939097115017151436536817351483258348430515742925619203384353071004825711259384517610840184668336845514357607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082F04AtanDown) = N3.frac (11412499139) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11412499139) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11412499139 : Int) * (4881677592775249679284003329050981822027385479094126074948110796929660065232790846368867377451997814512975035672993543921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) = N3.frac (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat)) = N3.frac (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-97326922819320300159939097115017151436536817351483258348430515742925619203384353071004825711259384517610840184668336845514357607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) - (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat))) = N3.frac (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-97326922819320300159939097115017151436536817351483258348430515742925619203384353071004825711259384517610840184668336845514357607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (55712141324423129585338714129267463730992188014582816330302763939636349338031909368751780221576113071959209298946533105550971184019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-95599586826182195985897397093204942715495788409725461844360151879735862379502268210530520042207079295249440726646996101951899556038103497174425909952341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) + (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat))) = N3.frac (-95599586826182195985897397093204942715495788409725461844360151879735862379502268210530520042207079295249440726646996101951899556038103497174425909952341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-45649996555 : Int) * 274877906944 - (-11412499139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082F04AtanUp - q11EdgeS005G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-95599586826182195985897397093204942715495788409725461844360151879735862379502268210530520042207079295249440726646996101951899556038103497174425909952341 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) + (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F04AtanUp - q11EdgeS005G009082F04AtanDown)) = N3.frac (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082F04AtanSeries.lo = N3.frac (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_437c8f304f8a1d09
  have hBridge53 : q11EdgeS005G009082F04AtanSeries.hi = N3.frac (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751e2b2af6e8bcb4
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) - (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat))) = q11EdgeS005G009082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082F04AtanDown * q11EdgeS005G009082F04AtanH0) + (((-q11EdgeS005G009082F04AtanDown) * q11EdgeS005G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F04AtanUp - q11EdgeS005G009082F04AtanDown)) = q11EdgeS005G009082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ccbf727ab037e4e6 : q11EdgeS005G009082F04AtanShifted.lo = N3.frac (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d96c50eeec6711dd : q11EdgeS005G009082F04AtanShifted.hi = N3.frac (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanShifted_exact : atanS q11EdgeS005G009082F04AtanReduced = q11EdgeS005G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082F04AtanReduced q11EdgeS005G009082F04AtanRatio q11EdgeS005G009082F04AtanIndex q11EdgeS005G009082F04AtanSeries q11EdgeS005G009082F04AtanShifted
    q11EdgeS005G009082F04AtanIndex_exact q11EdgeS005G009082F04AtanRatio_exact q11EdgeS005G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F04AtanSeries.lo = N3.frac (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_437c8f304f8a1d09
  have hBridge9 : q11EdgeS005G009082F04AtanSeries.hi = N3.frac (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751e2b2af6e8bcb4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-95599586826182196371982536471457230741893077325548985500136014820794779548500422312210420954768211220699277662169459690629219997737577918642656215204011 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082F04AtanSeries.lo) = N3.frac (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-95599586824086807164400077900578108096211617897728036238461896390111559914088386819614167437008469638967746018763185043663626916997075264831325290463061 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082F04AtanSeries.hi) = N3.frac (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082F04AtanShifted.lo = N3.frac (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccbf727ab037e4e6
  have hBridge21 : q11EdgeS005G009082F04AtanShifted.hi = N3.frac (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d96c50eeec6711dd
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082F04AtanSeries.lo) = q11EdgeS005G009082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082F04AtanSeries.hi) = q11EdgeS005G009082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_62c59e9cd07a2f6f : q11EdgeS005G009082F04AtanPositive.lo = N3.frac (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_029a0d83cd7ec479 : q11EdgeS005G009082F04AtanPositive.hi = N3.frac (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F04AtanPositive_exact : atanP q11EdgeS005G009082F04AtanMagnitude = q11EdgeS005G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082F04AtanMagnitude q11EdgeS005G009082F04AtanReduced q11EdgeS005G009082F04AtanShifted q11EdgeS005G009082F04AtanPositive
    q11EdgeS005G009082F04AtanReduced_exact q11EdgeS005G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04AtanMagnitude = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 192589239018750000000 < (933359431873183517861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G009082F04AtanShifted.lo = N3.frac (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccbf727ab037e4e6
  have hBridge24 : q11EdgeS005G009082F04AtanShifted.hi = N3.frac (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d96c50eeec6711dd
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (44708998363291388889477473898746200752162109343176885146677344240696717919171868061284235803004523232141271620352759447408401657795689054701546270376154504344175874747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F04AtanShifted.hi) = N3.frac (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (44708998363091557002023415507291940297994532220775082665904698675586651738515136946184536128674287822583077001240085623986921391730621917458475724843392073646236527941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F04AtanShifted.lo) = N3.frac (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082F04AtanPositive.lo = N3.frac (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62c59e9cd07a2f6f
  have hBridge46 : q11EdgeS005G009082F04AtanPositive.hi = N3.frac (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_029a0d83cd7ec479
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F04AtanShifted.hi) = q11EdgeS005G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F04AtanShifted.lo) = q11EdgeS005G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082F04AtanValue_exact : atanI q11EdgeS005G009082F04AtanArgument = q11EdgeS005G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082F04AtanArgument q11EdgeS005G009082F04AtanMagnitude q11EdgeS005G009082F04AtanPositive q11EdgeS005G009082F04AtanValue
    q11EdgeS005G009082F04AtanMagnitude_exact q11EdgeS005G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04AtanArgument = N3.frac (933359431873183517861) (192589239018750000000) := by simp only [q11EdgeS005G009082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (933359431873183517861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F04AtanPositive.lo = N3.frac (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62c59e9cd07a2f6f
  have hBridge10 : q11EdgeS005G009082F04AtanPositive.hi = N3.frac (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_029a0d83cd7ec479
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1503375730980 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76897532856039822122465265361033611454062081197634736153774957037700629336241033415529215831685211776103619598922614173518367109469886501850360520117645503177601056768 rfl
  have hInt13 : (300422353859575875410704520358605532350180866004042918155130630435683099122354891393451966372909039415658530593522490987619513811906377357972400527152931133932832058693 : Int) * 1099511627776 < ((1503375730980 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142819910032997474850322308414018226424759174015402178675054301159681979999909501519344516062838219225293886826645762901990154866270021016308766007882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G009082F04AtanPositive.lo) = N3.frac (1503375730980) 1099511627776 := root129_rdn_cert (1503375730980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1503375730982 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76897575031074115963432384098663450597629343959980355570190677136403383519402621401555548813847230956942759315846568266693915855997554781347445793181535917718963748863 rfl
  have hInt17 : (300422353859775707299257165964504979289212380995319979825297382276858349877155768799538579093920027499891093872107781966047981610099286380593013682564393102221567038139 : Int) * 1099511627776 ≤ (1503375730982 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142819867857963181009355189676388387281191911253056559258638581060979225816747913533318183080676200044454747109721808808814606119742352736811680734818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G009082F04AtanPositive.hi) = N3.frac (1503375730982) 1099511627776 := root129_rup_cert (1503375730982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082F04AtanValue.lo = N3.frac (375843932745) (274877906944) := by simp only [q11EdgeS005G009082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082F04AtanValue.hi = N3.frac (751687865491) (549755813888) := by simp only [q11EdgeS005G009082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1503375730980 : Int) * 274877906944 = (375843932745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082F04AtanPositive.lo) = q11EdgeS005G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1503375730982 : Int) * 549755813888 = (751687865491 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082F04AtanPositive.hi) = q11EdgeS005G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082F04 : EV := ⟨⟨((6169347317621 : Rat) / 1099511627776), ((3084673658815 : Rat) / 549755813888)⟩, ⟨((476025178253 : Rat) / 274877906944), ((1904100713013 : Rat) / 1099511627776)⟩, ⟨((375843932745 : Rat) / 274877906944), ((751687865491 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G009082F04AtU_exact : edge q11EdgeS005G009082F04U q11EdgeS005G009082Y = q11EdgeS005G009082F04 := by
  refine q11Edge082_exact q11EdgeS005G009082F04U q11EdgeS005G009082Y q11EdgeS005G009082F04LogArgument q11EdgeS005G009082F04AtanArgument q11EdgeS005G009082F04LogValue q11EdgeS005G009082F04AtanValue q11EdgeS005G009082F04
    q11EdgeS005G009082F04LogArgument_exact q11EdgeS005G009082F04AtanArgument_exact q11EdgeS005G009082F04LogValue_exact q11EdgeS005G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F04U = N3.frac (933359431873183517861) (168657192715339445000) := by simp only [q11EdgeS005G009082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (933359431873183517861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082F04LogValue.lo = N3.frac (476025178253) (137438953472) := by simp only [q11EdgeS005G009082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082F04LogValue.hi = N3.frac (1904100713013) (549755813888) := by simp only [q11EdgeS005G009082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (476025178253 : Int) * (274877906944 : Int) = (476025178253 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) = N3.frac (476025178253) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1904100713013 : Int) * (1099511627776 : Int) = (1904100713013 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) = N3.frac (1904100713013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082F04AtanValue.lo = N3.frac (375843932745) (274877906944) := by simp only [q11EdgeS005G009082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082F04AtanValue.hi = N3.frac (751687865491) (549755813888) := by simp only [q11EdgeS005G009082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((476025178253 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (201147271309 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (201147271309) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (46360136124643350644082606080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (933359431873183517861 : Int) * (201147271309 : Int) * (46360136124643350644082606080000 : Int) = (187742702871809347148733614350049 : Int) * 168657192715339445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (187742702871809347148733614350049) (46360136124643350644082606080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (375843932745 : Int) * (579501701558041883051032576 : Int) = (904793712464672559924609375 : Int) * 33731438543067889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.lo) = N3.frac (904793712464672559924609375) (579501701558041883051032576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46360136124643350644082606080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (46360136124643350644082606080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((187742702871809347148733614350049 : Int) * 579501701558041883051032576 + (904793712464672559924609375 : Int) * 46360136124643350644082606080000) * (46360136124643350644082606080000 : Int) = (260126199868983151942702364350049 : Int) * 46360136124643350644082606080000 * 579501701558041883051032576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.lo)) = N3.frac (260126199868983151942702364350049) (46360136124643350644082606080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1904100713013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (804589085237 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (804589085237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (933359431873183517861 : Int) * (804589085237 : Int) * (185440544498573402576330424320000 : Int) = (750970811488170748026807640918057 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (750970811488170748026807640918057) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (751687865491 : Int) * (1159003403116083766102065152 : Int) = (1809587424931752485336953125 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.hi) = N3.frac (1809587424931752485336953125) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((750970811488170748026807640918057 : Int) * 1159003403116083766102065152 + (1809587424931752485336953125 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (1040504799477251145680720140918057 : Int) * 185440544498573402576330424320000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.hi)) = N3.frac (1040504799477251145680720140918057) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46360136124643350644082606080000 : Nat) := by decide +kernel
  have hInt79 : (6169347317621 : Int) * 46360136124643350644082606080000 ≤ (260126199868983151942702364350049 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (260126199868983151942702364350049 : Int) * 1099511627776 < ((6169347317621 : Int)+1) * 46360136124643350644082606080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.lo))) = N3.frac (6169347317621) 1099511627776 := root129_rdn_cert (6169347317621 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt83 : ((6169347317630 : Int)-1) * 185440544498573402576330424320000 < (1040504799477251145680720140918057 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1040504799477251145680720140918057 : Int) * 1099511627776 ≤ (6169347317630 : Int) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.hi))) = N3.frac (6169347317630) 1099511627776 := root129_rup_cert (6169347317630 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082F04.g.lo = N3.frac (6169347317621) (1099511627776) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6169347317621 : Int) * 1099511627776 = (6169347317621 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.lo))) = q11EdgeS005G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082F04.g.hi = N3.frac (3084673658815) (549755813888) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6169347317630 : Int) * 549755813888 = (3084673658815 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F04AtanValue.hi))) = q11EdgeS005G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082F04.l.lo = N3.frac (476025178253) (274877906944) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (476025178253 : Int) * 274877906944 = (476025178253 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.lo) = q11EdgeS005G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082F04.l.hi = N3.frac (1904100713013) (1099511627776) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1904100713013 : Int) * 1099511627776 = (1904100713013 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F04LogValue.hi) = q11EdgeS005G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082F04.a.lo = N3.frac (375843932745) (274877906944) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (375843932745 : Int) * 274877906944 = (375843932745 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082F04AtanValue.lo = q11EdgeS005G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082F04.a.hi = N3.frac (751687865491) (549755813888) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (751687865491 : Int) * 549755813888 = (751687865491 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082F04AtanValue.hi = q11EdgeS005G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082F04_exact : edge (q11EdgeS005G009082X + frequencyEdge 4) q11EdgeS005G009082Y = q11EdgeS005G009082F04 := by
  rw [q11EdgeS005G009082F04U_exact]
  exact q11EdgeS005G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
