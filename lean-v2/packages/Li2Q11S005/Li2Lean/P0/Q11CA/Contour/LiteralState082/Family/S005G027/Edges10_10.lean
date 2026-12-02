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

def q11EdgeS005G027082F01U : Rat := ((21694757996078744362861 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082F01LogArgument : Rat := ((552306601508011946924549036047794384836105321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082F01AtanArgument : Rat := ((21694757996078744362861 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082F01U_exact : q11EdgeS005G027082X + frequencyEdge 1 = q11EdgeS005G027082F01U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 2 + (3 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (21694757996078744362861 : Int) * 13704999256244439445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X + frequencyEdge 1) = N3.frac (21694757996078744362861) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082F01U = N3.frac (21694757996078744362861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21694757996078744362861 : Int) * 13704999256244439445000 = (21694757996078744362861 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X + frequencyEdge 1) = q11EdgeS005G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082F01LogArgument_exact : q11EdgeS005G027082F01U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082F01LogArgument := by
  have hBridge1 : q11EdgeS005G027082F01U = N3.frac (21694757996078744362861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21694757996078744362861 : Int) * (21694757996078744362861 : Int) * (187827004613660638359783856482271908025000000 : Int) = (470662524508422615807643411047794384836105321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01U * q11EdgeS005G027082F01U) = N3.frac (470662524508422615807643411047794384836105321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01U ^ 2) = (q11EdgeS005G027082F01U * q11EdgeS005G027082F01U) := pow_two q11EdgeS005G027082F01U
  have hBridge8 : (q11EdgeS005G027082F01U ^ 2) = N3.frac (470662524508422615807643411047794384836105321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((470662524508422615807643411047794384836105321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082F01U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082F01LogArgument = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 = (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082F01U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082F01AtanArgument_exact : q11EdgeS005G027082F01U / q11EdgeS005G027082Y = q11EdgeS005G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G027082F01U = N3.frac (21694757996078744362861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21694757996078744362861 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (21694757996078744362861 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01U / q11EdgeS005G027082Y) = N3.frac (21694757996078744362861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082F01AtanArgument = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21694757996078744362861 : Int) * 9035711206075000000000 = (21694757996078744362861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F01U / q11EdgeS005G027082Y) = q11EdgeS005G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082F01LogK : Int := 2
def q11EdgeS005G027082F01LogDown : Rat := ((101035047467 : Rat) / 137438953472)
def q11EdgeS005G027082F01LogUp : Rat := ((808280379737 : Rat) / 1099511627776)
def q11EdgeS005G027082F01LogY : Rat := ((-36403906005 : Rat) / 238474000939)
theorem q11EdgeS005G027082F01LogK_exact : logRed q11EdgeS005G027082F01LogArgument = q11EdgeS005G027082F01LogK := by
  have hBridge1 : q11EdgeS005G027082F01LogArgument = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-88882527186455071662338733487741217221010919 : Int) * 552306601508011946924549036047794384836105321 + (261359683740727340711652754687820461178215135 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082F01LogArgument.num = (552306601508011946924549036047794384836105321 : Int) ∧ q11EdgeS005G027082F01LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (-88882527186455071662338733487741217221010919) (261359683740727340711652754687820461178215135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 552306601508011946924549036047794384836105321 := by decide +kernel
  have hInt6 : (552306601508011946924549036047794384836105321 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 552306601508011946924549036047794384836105321 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (375654009227321276719567712964543816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (552306601508011946924549036047794384836105321 : Int) * 1 * (375654009227321276719567712964543816050000000 : Int) = (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F01LogArgument / pow2z (1 : Int)) = N3.frac (552306601508011946924549036047794384836105321) (375654009227321276719567712964543816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (375654009227321276719567712964543816050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 375654009227321276719567712964543816050000000 < (552306601508011946924549036047794384836105321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 147 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 552306601508011946924549036047794384836105321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082F01LogArgument (1) he hBridge42
theorem q11EdgeS005G027082F01LogDown_exact : rdn (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK) = q11EdgeS005G027082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogArgument = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (552306601508011946924549036047794384836105321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK) = N3.frac (552306601508011946924549036047794384836105321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (751308018454642553439135425929087632100000000 : Nat) := by decide +kernel
  have hInt17 : (808280379736 : Int) * 751308018454642553439135425929087632100000000 ≤ (552306601508011946924549036047794384836105321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (552306601508011946924549036047794384836105321 : Int) * 1099511627776 < ((808280379736 : Int)+1) * 751308018454642553439135425929087632100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK)) = N3.frac (808280379736) 1099511627776 := root129_rdn_cert (808280379736 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F01LogDown = N3.frac (101035047467) (137438953472) := by simp only [q11EdgeS005G027082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808280379736 : Int) * 137438953472 = (101035047467 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK)) = q11EdgeS005G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F01LogUp_exact : rup (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK) = q11EdgeS005G027082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogArgument = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (552306601508011946924549036047794384836105321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (552306601508011946924549036047794384836105321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK) = N3.frac (552306601508011946924549036047794384836105321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (751308018454642553439135425929087632100000000 : Nat) := by decide +kernel
  have hInt17 : ((808280379737 : Int)-1) * 751308018454642553439135425929087632100000000 < (552306601508011946924549036047794384836105321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (552306601508011946924549036047794384836105321 : Int) * 1099511627776 ≤ (808280379737 : Int) * 751308018454642553439135425929087632100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK)) = N3.frac (808280379737) 1099511627776 := root129_rup_cert (808280379737 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F01LogUp = N3.frac (808280379737) (1099511627776) := by simp only [q11EdgeS005G027082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808280379737 : Int) * 1099511627776 = (808280379737 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082F01LogArgument / pow2z q11EdgeS005G027082F01LogK)) = q11EdgeS005G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F01LogY_exact : logCoordinate q11EdgeS005G027082F01LogDown = q11EdgeS005G027082F01LogY := by
  have hBridge1 : q11EdgeS005G027082F01LogDown = N3.frac (101035047467) (137438953472) := by simp only [q11EdgeS005G027082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((101035047467 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-36403906005 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082F01LogDown - (1 : Rat)) = N3.frac (-36403906005) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((101035047467 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (238474000939 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F01LogDown + (1 : Rat)) = N3.frac (238474000939) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-36403906005 : Int) * 137438953472 * (238474000939 : Int) = (-36403906005 : Int) * 137438953472 * (238474000939 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082F01LogDown - (1 : Rat)) / (q11EdgeS005G027082F01LogDown + (1 : Rat))) = N3.frac (-36403906005) (238474000939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082F01LogDown = ((q11EdgeS005G027082F01LogDown - (1 : Rat)) / (q11EdgeS005G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082F01LogDown = N3.frac (-36403906005) (238474000939) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-36403906005 : Int) * 238474000939 = (-36403906005 : Int) * 238474000939 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082F01LogDown = q11EdgeS005G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082F01LogH0 : Rat := ((46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252 : Rat) / 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277)
def q11EdgeS005G027082F01LogH1 : Rat := ((816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717 : Rat) / 2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911)
def q11EdgeS005G027082F01LogH2 : Rat := ((14402491543523819563146656064118856023158382492520214534948901469432672 : Rat) / 70812015819696821770628914841355060033219595330793096241534952723818985)
def q11EdgeS005G027082F01LogH3 : Rat := ((36233072870307911094448004226242913695566514951 : Rat) / 249031839931485167090887614836438983924105981757)
def q11EdgeS005G027082F01LogH4 : Rat := ((637495539714183777239156 : Rat) / 5630115063261563115290379)
def q11EdgeS005G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F01LogP1 : Rat := ((1325244372420875060025 : Rat) / 56869849123854172881721)
def q11EdgeS005G027082F01LogP2 : Rat := ((1756272646633198993403722674751047353000625 : Rat) / 3234179739369937234946592400473233557455921841)
def q11EdgeS005G027082F01LogP3 : Rat := ((2327490441387363069936361839069173365463876200358255410737515625 : Rat) / 183927313817394342261373804782740415670700247612449600627363513568361)
def q11EdgeS005G027082F01LogP4 : Rat := ((3084493609311981459580326101717926283221658834146262524613390623791745418191250390625 : Rat) / 10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281)
def q11EdgeS005G027082F01LogP5 : Rat := ((4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625 : Rat) / 594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601)
def q11EdgeS005G027082F01LogP6 : Rat := ((5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625 : Rat) / 33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321)
theorem q11EdgeS005G027082F01LogH6_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 6 0 = q11EdgeS005G027082F01LogH6 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082F01LogH5_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 5 1 = q11EdgeS005G027082F01LogH5 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56869849123854172881721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH6)) = q11EdgeS005G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 5 0 q11EdgeS005G027082F01LogH6 q11EdgeS005G027082F01LogH5 q11EdgeS005G027082F01LogH6_exact hBridge32
theorem q11EdgeS005G027082F01LogH4_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 4 2 = q11EdgeS005G027082F01LogH4 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH4 = N3.frac (637495539714183777239156) (5630115063261563115290379) := by simp only [q11EdgeS005G027082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (625568340362395901698931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (1 : Int) * (625568340362395901698931 : Int) = (1325244372420875060025 : Int) * 56869849123854172881721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH5) = N3.frac (1325244372420875060025) (625568340362395901698931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (625568340362395901698931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5630115063261563115290379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 625568340362395901698931 + (1325244372420875060025 : Int) * 9) * (5630115063261563115290379 : Int) = (637495539714183777239156 : Int) * 9 * 625568340362395901698931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH5)) = N3.frac (637495539714183777239156) (5630115063261563115290379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5630115063261563115290379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5630115063261563115290379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (637495539714183777239156 : Int) * 5630115063261563115290379 = (637495539714183777239156 : Int) * 5630115063261563115290379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH5)) = q11EdgeS005G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 4 1 q11EdgeS005G027082F01LogH5 q11EdgeS005G027082F01LogH4 q11EdgeS005G027082F01LogH5_exact hBridge32
theorem q11EdgeS005G027082F01LogH3_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 3 3 = q11EdgeS005G027082F01LogH3 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH3 = N3.frac (36233072870307911094448004226242913695566514951) (249031839931485167090887614836438983924105981757) := by simp only [q11EdgeS005G027082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH4 = N3.frac (637495539714183777239156) (5630115063261563115290379) := by simp only [q11EdgeS005G027082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5630115063261563115290379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35575977133069309584412516405205569132015140251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (637495539714183777239156 : Int) * (35575977133069309584412516405205569132015140251 : Int) = (93870819605514501433641117291049223364482100 : Int) * 56869849123854172881721 * 5630115063261563115290379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH4) = N3.frac (93870819605514501433641117291049223364482100) (35575977133069309584412516405205569132015140251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35575977133069309584412516405205569132015140251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249031839931485167090887614836438983924105981757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35575977133069309584412516405205569132015140251 + (93870819605514501433641117291049223364482100 : Int) * 7) * (249031839931485167090887614836438983924105981757 : Int) = (36233072870307911094448004226242913695566514951 : Int) * 7 * 35575977133069309584412516405205569132015140251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH4)) = N3.frac (36233072870307911094448004226242913695566514951) (249031839931485167090887614836438983924105981757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249031839931485167090887614836438983924105981757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249031839931485167090887614836438983924105981757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36233072870307911094448004226242913695566514951 : Int) * 249031839931485167090887614836438983924105981757 = (36233072870307911094448004226242913695566514951 : Int) * 249031839931485167090887614836438983924105981757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH4)) = q11EdgeS005G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 3 2 q11EdgeS005G027082F01LogH4 q11EdgeS005G027082F01LogH3 q11EdgeS005G027082F01LogH4_exact hBridge32
theorem q11EdgeS005G027082F01LogH2_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 2 4 = q11EdgeS005G027082F01LogH2 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH2 = N3.frac (14402491543523819563146656064118856023158382492520214534948901469432672) (70812015819696821770628914841355060033219595330793096241534952723818985) := by simp only [q11EdgeS005G027082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH3 = N3.frac (36233072870307911094448004226242913695566514951) (249031839931485167090887614836438983924105981757) := by simp only [q11EdgeS005G027082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (249031839931485167090887614836438983924105981757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14162403163939364354125782968271012006643919066158619248306990544763797 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (36233072870307911094448004226242913695566514951 : Int) * (14162403163939364354125782968271012006643919066158619248306990544763797 : Int) = (48017675916891041804174619169568803302892685272319057328382184933775 : Int) * 56869849123854172881721 * 249031839931485167090887614836438983924105981757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH3) = N3.frac (48017675916891041804174619169568803302892685272319057328382184933775) (14162403163939364354125782968271012006643919066158619248306990544763797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14162403163939364354125782968271012006643919066158619248306990544763797 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70812015819696821770628914841355060033219595330793096241534952723818985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14162403163939364354125782968271012006643919066158619248306990544763797 + (48017675916891041804174619169568803302892685272319057328382184933775 : Int) * 5) * (70812015819696821770628914841355060033219595330793096241534952723818985 : Int) = (14402491543523819563146656064118856023158382492520214534948901469432672 : Int) * 5 * 14162403163939364354125782968271012006643919066158619248306990544763797 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH3)) = N3.frac (14402491543523819563146656064118856023158382492520214534948901469432672) (70812015819696821770628914841355060033219595330793096241534952723818985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70812015819696821770628914841355060033219595330793096241534952723818985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70812015819696821770628914841355060033219595330793096241534952723818985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14402491543523819563146656064118856023158382492520214534948901469432672 : Int) * 70812015819696821770628914841355060033219595330793096241534952723818985 = (14402491543523819563146656064118856023158382492520214534948901469432672 : Int) * 70812015819696821770628914841355060033219595330793096241534952723818985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH3)) = q11EdgeS005G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 2 3 q11EdgeS005G027082F01LogH3 q11EdgeS005G027082F01LogH2 q11EdgeS005G027082F01LogH3_exact hBridge32
theorem q11EdgeS005G027082F01LogH1_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 1 5 = q11EdgeS005G027082F01LogH1 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH1 = N3.frac (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717) (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911) := by simp only [q11EdgeS005G027082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH2 = N3.frac (14402491543523819563146656064118856023158382492520214534948901469432672) (70812015819696821770628914841355060033219595330793096241534952723818985) := by simp only [q11EdgeS005G027082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70812015819696821770628914841355060033219595330793096241534952723818985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (14402491543523819563146656064118856023158382492520214534948901469432672 : Int) * (805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637 : Int) = (3817364173378836883378749403649960646526600368063372686058996677174134993435454106139227360 : Int) * 56869849123854172881721 * 70812015819696821770628914841355060033219595330793096241534952723818985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH2) = N3.frac (3817364173378836883378749403649960646526600368063372686058996677174134993435454106139227360) (805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637 + (3817364173378836883378749403649960646526600368063372686058996677174134993435454106139227360 : Int) * 3) * (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 : Int) = (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717 : Int) * 3 * 805413731164426625862294314810688154966074622312487758983884028519913514026690023130763854637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH2)) = N3.frac (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717) (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717 : Int) * 2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 = (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717 : Int) * 2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH2)) = q11EdgeS005G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 1 4 q11EdgeS005G027082F01LogH2 q11EdgeS005G027082F01LogH1 q11EdgeS005G027082F01LogH2_exact hBridge32
theorem q11EdgeS005G027082F01LogH0_exact : hsum (q11EdgeS005G027082F01LogY ^ 2) 0 6 = q11EdgeS005G027082F01LogH0 := by
  have hBridge1 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge8 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F01LogH0 = N3.frac (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252) (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277) := by simp only [q11EdgeS005G027082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F01LogH1 = N3.frac (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717) (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911) := by simp only [q11EdgeS005G027082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1325244372420875060025 : Int) * (816865823684563136512430563021638036905654423416677877042061018551435919006996385449181536717 : Int) * (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) = (360848945286970017505792629476929535000241091255449279401433479734015014938406006467627055220465974192296372145975 : Int) * 56869849123854172881721 * 2416241193493279877586882944432064464898223866937463276951652085559740542080070069392291563911 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH1) = N3.frac (360848945286970017505792629476929535000241091255449279401433479734015014938406006467627055220465974192296372145975) (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 + (360848945286970017505792629476929535000241091255449279401433479734015014938406006467627055220465974192296372145975 : Int) * 1) * (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) = (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252 : Int) * 1 * 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH1)) = N3.frac (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252) (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252 : Int) * 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 = (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252 : Int) * 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F01LogY ^ 2) * q11EdgeS005G027082F01LogH1)) = q11EdgeS005G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 0 5 q11EdgeS005G027082F01LogH1 q11EdgeS005G027082F01LogH0 q11EdgeS005G027082F01LogH1_exact hBridge32
theorem q11EdgeS005G027082F01LogP0_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F01LogP0 := by
  have hBridge1 : q11EdgeS005G027082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082F01LogP1_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F01LogP1 := by
  have hBridge1 : q11EdgeS005G027082F01LogP1 = N3.frac (1325244372420875060025) (56869849123854172881721) := by simp only [q11EdgeS005G027082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1325244372420875060025 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 1 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP0 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1325244372420875060025 : Int) * 56869849123854172881721 = (1325244372420875060025 : Int) * 56869849123854172881721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP0 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 0 q11EdgeS005G027082F01LogP0 q11EdgeS005G027082F01LogP1 q11EdgeS005G027082F01LogP0_exact hBridge19
theorem q11EdgeS005G027082F01LogP2_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F01LogP2 := by
  have hBridge1 : q11EdgeS005G027082F01LogP2 = N3.frac (1756272646633198993403722674751047353000625) (3234179739369937234946592400473233557455921841) := by simp only [q11EdgeS005G027082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP1 = N3.frac (1325244372420875060025) (56869849123854172881721) := by simp only [q11EdgeS005G027082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3234179739369937234946592400473233557455921841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1325244372420875060025 : Int) * (1325244372420875060025 : Int) * (3234179739369937234946592400473233557455921841 : Int) = (1756272646633198993403722674751047353000625 : Int) * 56869849123854172881721 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP1 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (1756272646633198993403722674751047353000625) (3234179739369937234946592400473233557455921841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3234179739369937234946592400473233557455921841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3234179739369937234946592400473233557455921841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1756272646633198993403722674751047353000625 : Int) * 3234179739369937234946592400473233557455921841 = (1756272646633198993403722674751047353000625 : Int) * 3234179739369937234946592400473233557455921841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP1 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 1 q11EdgeS005G027082F01LogP1 q11EdgeS005G027082F01LogP2 q11EdgeS005G027082F01LogP1_exact hBridge19
theorem q11EdgeS005G027082F01LogP3_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F01LogP3 := by
  have hBridge1 : q11EdgeS005G027082F01LogP3 = N3.frac (2327490441387363069936361839069173365463876200358255410737515625) (183927313817394342261373804782740415670700247612449600627363513568361) := by simp only [q11EdgeS005G027082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP2 = N3.frac (1756272646633198993403722674751047353000625) (3234179739369937234946592400473233557455921841) := by simp only [q11EdgeS005G027082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (3234179739369937234946592400473233557455921841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (183927313817394342261373804782740415670700247612449600627363513568361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1756272646633198993403722674751047353000625 : Int) * (1325244372420875060025 : Int) * (183927313817394342261373804782740415670700247612449600627363513568361 : Int) = (2327490441387363069936361839069173365463876200358255410737515625 : Int) * 3234179739369937234946592400473233557455921841 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP2 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (2327490441387363069936361839069173365463876200358255410737515625) (183927313817394342261373804782740415670700247612449600627363513568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183927313817394342261373804782740415670700247612449600627363513568361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (183927313817394342261373804782740415670700247612449600627363513568361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2327490441387363069936361839069173365463876200358255410737515625 : Int) * 183927313817394342261373804782740415670700247612449600627363513568361 = (2327490441387363069936361839069173365463876200358255410737515625 : Int) * 183927313817394342261373804782740415670700247612449600627363513568361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP2 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 2 q11EdgeS005G027082F01LogP2 q11EdgeS005G027082F01LogP3 q11EdgeS005G027082F01LogP2_exact hBridge19
theorem q11EdgeS005G027082F01LogP4_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F01LogP4 := by
  have hBridge1 : q11EdgeS005G027082F01LogP4 = N3.frac (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625) (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281) := by simp only [q11EdgeS005G027082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP3 = N3.frac (2327490441387363069936361839069173365463876200358255410737515625) (183927313817394342261373804782740415670700247612449600627363513568361) := by simp only [q11EdgeS005G027082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (183927313817394342261373804782740415670700247612449600627363513568361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2327490441387363069936361839069173365463876200358255410737515625 : Int) * (1325244372420875060025 : Int) * (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 : Int) = (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625 : Int) * 183927313817394342261373804782740415670700247612449600627363513568361 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP3 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625) (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625 : Int) * 10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 = (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625 : Int) * 10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP3 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 3 q11EdgeS005G027082F01LogP3 q11EdgeS005G027082F01LogP4 q11EdgeS005G027082F01LogP3_exact hBridge19
theorem q11EdgeS005G027082F01LogP5_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F01LogP5 := by
  have hBridge1 : q11EdgeS005G027082F01LogP5 = N3.frac (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625) (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601) := by simp only [q11EdgeS005G027082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP4 = N3.frac (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625) (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281) := by simp only [q11EdgeS005G027082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3084493609311981459580326101717926283221658834146262524613390623791745418191250390625 : Int) * (1325244372420875060025 : Int) * (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 : Int) = (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625 : Int) * 10459918586550995141068757335203742272286683406655685181608883487271604078268701599100829281 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP4 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625) (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625 : Int) * 594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 = (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625 : Int) * 594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP4 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 4 q11EdgeS005G027082F01LogP4 q11EdgeS005G027082F01LogP5 q11EdgeS005G027082F01LogP4_exact hBridge19
theorem q11EdgeS005G027082F01LogP6_exact : (q11EdgeS005G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F01LogP6 := by
  have hBridge1 : q11EdgeS005G027082F01LogP6 = N3.frac (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625) (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321) := by simp only [q11EdgeS005G027082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F01LogP5 = N3.frac (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625) (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601) := by simp only [q11EdgeS005G027082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge10 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge9.trans hBridge8
  have hInt11 : (594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4087707797508856654443081743978938197719987878525856647779787159693648734221864045799344047584101572265625 : Int) * (1325244372420875060025 : Int) * (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 : Int) = (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625 : Int) * 594853991864953089419727643296103328858732306835958971290000738240424832092788660873321946552115566772392626472601 * 56869849123854172881721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F01LogP5 * (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625) (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625 : Int) * 33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 = (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625 : Int) * 33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F01LogP5 * (q11EdgeS005G027082F01LogY ^ 2)) = q11EdgeS005G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01LogY ^ 2) 5 q11EdgeS005G027082F01LogP5 q11EdgeS005G027082F01LogP6 q11EdgeS005G027082F01LogP5_exact hBridge19
def q11EdgeS005G027082F01LogPositive : QI := ⟨((148239178369 : Rat) / 137438953472), ((1185913427065 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082F01LogPositive_exact : logPos q11EdgeS005G027082F01LogArgument q11EdgeS005G027082F01LogK = q11EdgeS005G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082F01LogArgument q11EdgeS005G027082F01LogK q11EdgeS005G027082F01LogDown q11EdgeS005G027082F01LogUp q11EdgeS005G027082F01LogY q11EdgeS005G027082F01LogH0 q11EdgeS005G027082F01LogP6 q11EdgeS005G027082F01LogPositive
    q11EdgeS005G027082F01LogDown_exact q11EdgeS005G027082F01LogUp_exact q11EdgeS005G027082F01LogY_exact q11EdgeS005G027082F01LogH0_exact q11EdgeS005G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01LogDown = N3.frac (101035047467) (137438953472) := by simp only [q11EdgeS005G027082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F01LogUp = N3.frac (808280379737) (1099511627776) := by simp only [q11EdgeS005G027082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F01LogY = N3.frac (-36403906005) (238474000939) := by simp only [q11EdgeS005G027082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082F01LogH0 = N3.frac (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252) (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277) := by simp only [q11EdgeS005G027082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F01LogP6 = N3.frac (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625) (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321) := by simp only [q11EdgeS005G027082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (101035047467 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (238474000939 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-36403906005 : Int) * 1 < (0 : Int) * 238474000939 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082F01LogY) = N3.frac (36403906005) (238474000939) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36403906005) (238474000939))
  have hInt18 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-36403906005 : Int) * (46164606318888357902824821163276885857122628717624290068731490324246727086083132893713416939733364615666528610536252 : Int) * (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) = (-1680571989190640837183233713608866510531806035594908342566956163347444825270657913478666885681428155231117257962604970452993260 : Int) * 238474000939 * 45803757373601387885319028533799956322122387626368840789330056844512712071144726887245789884512898641474232238390277 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0) = N3.frac (-1680571989190640837183233713608866510531806035594908342566956163347444825270657913478666885681428155231117257962604970452993260) (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1680571989190640837183233713608866510531806035594908342566956163347444825270657913478666885681428155231117257962604970452993260 : Int) * (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) = (-3361143978381281674366467427217733021063612071189816685133912326694889650541315826957333771362856310462234515925209940905986520 : Int) * 1 * 10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) = N3.frac (-3361143978381281674366467427217733021063612071189816685133912326694889650541315826957333771362856310462234515925209940905986520) (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8067398210277320913323035587805656582388419433743566321112687192963659351987845842395414399955949011310746012368894230426658854158183929701746515419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36403906005 : Int) * (5417211754749542166096643465451885445007354464225776395465791553890736432990237797671623242295719080453956025775491797119140625 : Int) * (8067398210277320913323035587805656582388419433743566321112687192963659351987845842395414399955949011310746012368894230426658854158183929701746515419 : Int) = (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 238474000939 * 33829256768082259735207165965455889282795354618108172524925623724424879335914540561955017369944680346422214442993512368039076547420226321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) = N3.frac (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125) (8067398210277320913323035587805656582388419433743566321112687192963659351987845842395414399955949011310746012368894230426658854158183929701746515419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (238474000939 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-36403906005 : Int) * (-36403906005 : Int) * (56869849123854172881721 : Int) = (1325244372420875060025 : Int) * 238474000939 * 238474000939 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) = N3.frac (1325244372420875060025) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082F01LogY ^ 2) = (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogY) := pow_two q11EdgeS005G027082F01LogY
  have hBridge39 : (q11EdgeS005G027082F01LogY ^ 2) = N3.frac (1325244372420875060025) (56869849123854172881721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 56869849123854172881721 - (1325244372420875060025 : Int) * 1) * (56869849123854172881721 : Int) = (55544604751433297821696 : Int) * 1 * 56869849123854172881721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2)) = N3.frac (55544604751433297821696) (56869849123854172881721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8067398210277320913323035587805656582388419433743566321112687192963659351987845842395414399955949011310746012368894230426658854158183929701746515419 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (56869849123854172881721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7879402739162842743612718051462092279188933687249352285022869557773172680373704498449641290439257066229996334973202426198986692164231917440486866944 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (55544604751433297821696 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 56869849123854172881721 * (7879402739162842743612718051462092279188933687249352285022869557773172680373704498449641290439257066229996334973202426198986692164231917440486866944 : Int) = (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 8067398210277320913323035587805656582388419433743566321112687192963659351987845842395414399955949011310746012368894230426658854158183929701746515419 * (55544604751433297821696 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))) = N3.frac (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125) (7879402739162842743612718051462092279188933687249352285022869557773172680373704498449641290439257066229996334973202426198986692164231917440486866944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7879402739162842743612718051462092279188933687249352285022869557773172680373704498449641290439257066229996334973202426198986692164231917440486866944 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * (3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 : Int) = (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 1 * 7879402739162842743612718051462092279188933687249352285022869557773172680373704498449641290439257066229996334973202426198986692164231917440486866944 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2)))) = N3.frac (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125) (3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G027082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G027082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((808280379737 : Int) * 137438953472 - (101035047467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (808280379736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (101035047467 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (808280379736 : Int) = (1 : Int) * 1099511627776 * (101035047467 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) / q11EdgeS005G027082F01LogDown) = N3.frac (1) (808280379736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3361143978381281674366467427217733021063612071189816685133912326694889650541315826957333771362856310462234515925209940905986520 : Int) * 3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 - (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103) * (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) = (-93346706911109168271601504409799422702727444130716297524305355093478953325945136908604262079017889471206867953974042765211639063642979514534495159585 : Int) * 10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 * 3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) = N3.frac (-93346706911109168271601504409799422702727444130716297524305355093478953325945136908604262079017889471206867953974042765211639063642979514534495159585) (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-93346706911109168271601504409799422702727444130716297524305355093478953325945136908604262079017889471206867953974042765211639063642979514534495159585 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) * (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Int) = (156018924313169716336280184879791400453729255162909338782377287706060053299310375257958644810759583399123226075608833401435799936171530190529443866512044200508303723 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogK : Rat) * L2.lo)) = N3.frac (156018924313169716336280184879791400453729255162909338782377287706060053299310375257958644810759583399123226075608833401435799936171530190529443866512044200508303723) (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3361143978381281674366467427217733021063612071189816685133912326694889650541315826957333771362856310462234515925209940905986520 : Int) * 3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 + (197207667529083445331366306462307902590075328449392298998684383920761261146805597869035980368306697818730847892734360614973725098876953125 : Int) * 10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103) * (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) = (-93346706880739187472122653828769011507532027131844696943098941047681558202147902691996200007186348494487636489889492189730547528937025849307444378335 : Int) * 10923005278921945548375273234883978577199973253283604919555037477119247875451604234513951044043125692184537883162186989146470103 * 3939701369581421371806359025731046139594466843624676142511434778886586340186852249224820645219628533114998167486601213099493346082115958720243433472 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) = N3.frac (-93346706880739187472122653828769011507532027131844696943098941047681558202147902691996200007186348494487636489889492189730547528937025849307444378335) (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (808280379736 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-93346706880739187472122653828769011507532027131844696943098941047681558202147902691996200007186348494487636489889492189730547528937025849307444378335 : Int) * 808280379736 + (1 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) * (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) = (-93346706880363875868546612914633294831700900617097188972099518585741769427457650548658743035842568220968354246197092565690110231479259480937630366431 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 * 808280379736 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) / q11EdgeS005G027082F01LogDown)) = N3.frac (-93346706880363875868546612914633294831700900617097188972099518585741769427457650548658743035842568220968354246197092565690110231479259480937630366431) (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-93346706880363875868546612914633294831700900617097188972099518585741769427457650548658743035842568220968354246197092565690110231479259480937630366431 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344) * (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Int) = (156018924327830214194166311162522297766983002532476108219072093042847937069506454185901899920338715716007808636692041959337772969102217437049575344082885921872762517 : Int) * 303357005457769445629089644981290552748773946959100062973380477974267148194387623190311189681911397049854858896468293408660987648322928821458744377344 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) / q11EdgeS005G027082F01LogDown)) + ((q11EdgeS005G027082F01LogK : Rat) * L2.hi)) = N3.frac (156018924327830214194166311162522297766983002532476108219072093042847937069506454185901899920338715716007808636692041959337772969102217437049575344082885921872762517) (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1185913426952 : Int) * 144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 ≤ (156018924313169716336280184879791400453729255162909338782377287706060053299310375257958644810759583399123226075608833401435799936171530190529443866512044200508303723 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (156018924313169716336280184879791400453729255162909338782377287706060053299310375257958644810759583399123226075608833401435799936171530190529443866512044200508303723 : Int) * 1099511627776 < ((1185913426952 : Int)+1) * 144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogK : Rat) * L2.lo))) = N3.frac (1185913426952) 1099511627776 := root129_rdn_cert (1185913426952 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1185913427065 : Int)-1) * 144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 < (156018924327830214194166311162522297766983002532476108219072093042847937069506454185901899920338715716007808636692041959337772969102217437049575344082885921872762517 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (156018924327830214194166311162522297766983002532476108219072093042847937069506454185901899920338715716007808636692041959337772969102217437049575344082885921872762517 : Int) * 1099511627776 ≤ (1185913427065 : Int) * 144651892403492663206620047083516384481799100379514724241914977061399053666299640269427866784053514981200627754434725479441160034333671961526272000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) / q11EdgeS005G027082F01LogDown)) + ((q11EdgeS005G027082F01LogK : Rat) * L2.hi))) = N3.frac (1185913427065) 1099511627776 := root129_rup_cert (1185913427065 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082F01LogPositive.lo = N3.frac (148239178369) (137438953472) := by simp only [q11EdgeS005G027082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082F01LogPositive.hi = N3.frac (1185913427065) (1099511627776) := by simp only [q11EdgeS005G027082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1185913426952 : Int) * 137438953472 = (148239178369 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogK : Rat) * L2.lo))) = q11EdgeS005G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1185913427065 : Int) * 1099511627776 = (1185913427065 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082F01LogY * q11EdgeS005G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F01LogY) * q11EdgeS005G027082F01LogP6) / ((1 : Rat) - (q11EdgeS005G027082F01LogY ^ 2))))) + ((q11EdgeS005G027082F01LogUp - q11EdgeS005G027082F01LogDown) / q11EdgeS005G027082F01LogDown)) + ((q11EdgeS005G027082F01LogK : Rat) * L2.hi))) = q11EdgeS005G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082F01LogValue : QI := ⟨((148239178369 : Rat) / 137438953472), ((1185913427065 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082F01LogValue_exact : logI q11EdgeS005G027082F01LogArgument = q11EdgeS005G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082F01LogArgument q11EdgeS005G027082F01LogK q11EdgeS005G027082F01LogPositive q11EdgeS005G027082F01LogValue q11EdgeS005G027082F01LogK_exact q11EdgeS005G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01LogArgument = N3.frac (552306601508011946924549036047794384836105321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (552306601508011946924549036047794384836105321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F01LogPositive.lo = N3.frac (148239178369) (137438953472) := by simp only [q11EdgeS005G027082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082F01LogPositive.hi = N3.frac (1185913427065) (1099511627776) := by simp only [q11EdgeS005G027082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082F01LogValue.lo = N3.frac (148239178369) (137438953472) := by simp only [q11EdgeS005G027082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082F01LogValue.hi = N3.frac (1185913427065) (1099511627776) := by simp only [q11EdgeS005G027082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (148239178369 : Int) * 137438953472 = (148239178369 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F01LogPositive.lo = q11EdgeS005G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1185913427065 : Int) * 1099511627776 = (1185913427065 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082F01LogPositive.hi = q11EdgeS005G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082F01AtanMagnitude : Rat := ((21694757996078744362861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F01AtanReduced : Rat := ((9035711206075000000000 : Rat) / 21694757996078744362861)
def q11EdgeS005G027082F01AtanRatio : Rat := ((-3623335583928744362861 : Rat) / 52425227198232488725722)
def q11EdgeS005G027082F01AtanDown : Rat := ((-37996016601 : Rat) / 549755813888)
def q11EdgeS005G027082F01AtanUp : Rat := ((-75992033201 : Rat) / 1099511627776)
def q11EdgeS005G027082F01AtanIndex : Nat := 2
theorem q11EdgeS005G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082F01AtanArgument = q11EdgeS005G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082F01AtanArgument = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (21694757996078744362861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F01AtanMagnitude = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21694757996078744362861 : Int) * 9035711206075000000000 = (21694757996078744362861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F01AtanArgument = q11EdgeS005G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082F01AtanMagnitude = q11EdgeS005G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G027082F01AtanMagnitude = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (21694757996078744362861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (21694757996078744362861 : Int) = (9035711206075000000000 : Int) * 1 * (21694757996078744362861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082F01AtanMagnitude) = N3.frac (9035711206075000000000) (21694757996078744362861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082F01AtanReduced = N3.frac (9035711206075000000000) (21694757996078744362861) := by simp only [q11EdgeS005G027082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 21694757996078744362861 = (9035711206075000000000 : Int) * 21694757996078744362861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082F01AtanMagnitude) = q11EdgeS005G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082F01AtanIndex_exact : atIdx q11EdgeS005G027082F01AtanReduced = q11EdgeS005G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G027082F01AtanReduced = N3.frac (9035711206075000000000) (21694757996078744362861) := by simp only [q11EdgeS005G027082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (21694757996078744362861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 21694757996078744362861 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (21694757996078744362861 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 21694757996078744362861 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (21694757996078744362861 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9035711206075000000000 : Int) * 8 < (5 : Int) * 21694757996078744362861 := by decide +kernel
  have hBridge37 : q11EdgeS005G027082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G027082F01AtanIndex]
theorem q11EdgeS005G027082F01AtanRatio_exact : (q11EdgeS005G027082F01AtanReduced - (q11EdgeS005G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082F01AtanReduced * ((q11EdgeS005G027082F01AtanIndex : Rat) / 4)) = q11EdgeS005G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G027082F01AtanReduced = N3.frac (9035711206075000000000) (21694757996078744362861) := by simp only [q11EdgeS005G027082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G027082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G027082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43389515992157488725722 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 2 - (1 : Int) * 21694757996078744362861) * (43389515992157488725722 : Int) = (-3623335583928744362861 : Int) * 21694757996078744362861 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082F01AtanReduced - ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3623335583928744362861) (43389515992157488725722) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (21694757996078744362861 : Int) = (4517855603037500000000 : Int) * 21694757996078744362861 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F01AtanReduced * ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4517855603037500000000) (21694757996078744362861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21694757996078744362861 + (4517855603037500000000 : Int) * 1) * (21694757996078744362861 : Int) = (26212613599116244362861 : Int) * 1 * 21694757996078744362861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082F01AtanReduced * ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26212613599116244362861) (21694757996078744362861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (43389515992157488725722 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21694757996078744362861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52425227198232488725722 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26212613599116244362861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3623335583928744362861 : Int) * 21694757996078744362861 * (52425227198232488725722 : Int) = (-3623335583928744362861 : Int) * 43389515992157488725722 * (26212613599116244362861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082F01AtanReduced - ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F01AtanReduced * ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3623335583928744362861) (52425227198232488725722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082F01AtanRatio = N3.frac (-3623335583928744362861) (52425227198232488725722) := by simp only [q11EdgeS005G027082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (52425227198232488725722 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (52425227198232488725722 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3623335583928744362861 : Int) * 52425227198232488725722 = (-3623335583928744362861 : Int) * 52425227198232488725722 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082F01AtanReduced - ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F01AtanReduced * ((q11EdgeS005G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082F01AtanDown_exact : rdn q11EdgeS005G027082F01AtanRatio = q11EdgeS005G027082F01AtanDown := by
  have hBridge1 : q11EdgeS005G027082F01AtanRatio = N3.frac (-3623335583928744362861) (52425227198232488725722) := by simp only [q11EdgeS005G027082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (52425227198232488725722 : Nat) := by decide +kernel
  have hInt3 : (-75992033202 : Int) * 52425227198232488725722 ≤ (-3623335583928744362861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3623335583928744362861 : Int) * 1099511627776 < ((-75992033202 : Int)+1) * 52425227198232488725722 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082F01AtanRatio) = N3.frac (-75992033202) 1099511627776 := root129_rdn_cert (-75992033202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-75992033202 : Int) * 549755813888 = (-37996016601 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082F01AtanRatio) = q11EdgeS005G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082F01AtanUp_exact : rup q11EdgeS005G027082F01AtanRatio = q11EdgeS005G027082F01AtanUp := by
  have hBridge1 : q11EdgeS005G027082F01AtanRatio = N3.frac (-3623335583928744362861) (52425227198232488725722) := by simp only [q11EdgeS005G027082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (52425227198232488725722 : Nat) := by decide +kernel
  have hInt3 : ((-75992033201 : Int)-1) * 52425227198232488725722 < (-3623335583928744362861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3623335583928744362861 : Int) * 1099511627776 ≤ (-75992033201 : Int) * 52425227198232488725722 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082F01AtanRatio) = N3.frac (-75992033201) 1099511627776 := root129_rup_cert (-75992033201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F01AtanUp = N3.frac (-75992033201) (1099511627776) := by simp only [q11EdgeS005G027082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-75992033201 : Int) * 1099511627776 = (-75992033201 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082F01AtanRatio) = q11EdgeS005G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082F01AtanH0 : Rat := ((969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G027082F01AtanH1 : Rat := ((3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G027082F01AtanH2 : Rat := ((2118511708577154593583506840205357625604466091260682646679180257159720813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G027082F01AtanH3 : Rat := ((1001063913708389430907073131936197198212514335271 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G027082F01AtanH4 : Rat := ((3311552728442339022103175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F01AtanP1 : Rat := ((1443697277543467593201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082F01AtanP2 : Rat := ((2084261829186420098179411852213687621426401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082F01AtanP3 : Rat := ((3009043128484202581028347055213286322394208295175529590029499601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082F01AtanP4 : Rat := ((4344147372603521830622313487483578075513963213664997236279429369760176871745859812801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082F01AtanP5 : Rat := ((6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082F01AtanP6 : Rat := ((9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082F01AtanH6_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 6 0 = q11EdgeS005G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082F01AtanH5_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 5 1 = q11EdgeS005G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1443697277543467593201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH6)) = q11EdgeS005G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 5 0 q11EdgeS005G027082F01AtanH6 q11EdgeS005G027082F01AtanH5 q11EdgeS005G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_acc7733a890bb00c : q11EdgeS005G027082F01AtanH4 = N3.frac (3311552728442339022103175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanH4_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 4 2 = q11EdgeS005G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH4 = N3.frac (3311552728442339022103175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_acc7733a890bb00c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1443697277543467593201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1443697277543467593201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH5) = N3.frac (-1443697277543467593201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1443697277543467593201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311552728442339022103175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH5)) = N3.frac (3311552728442339022103175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311552728442339022103175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311552728442339022103175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH5)) = q11EdgeS005G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 4 1 q11EdgeS005G027082F01AtanH5 q11EdgeS005G027082F01AtanH4 q11EdgeS005G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9cc39a84fa3b1d33 : q11EdgeS005G027082F01AtanH3 = N3.frac (1001063913708389430907073131936197198212514335271) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanH3_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 3 3 = q11EdgeS005G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH3 = N3.frac (1001063913708389430907073131936197198212514335271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cc39a84fa3b1d33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH4 = N3.frac (3311552728442339022103175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_acc7733a890bb00c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1443697277543467593201 : Int) * (3311552728442339022103175 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-531208850943760765422884365178196828705612575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH4) = N3.frac (-531208850943760765422884365178196828705612575) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-531208850943760765422884365178196828705612575 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001063913708389430907073131936197198212514335271 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH4)) = N3.frac (1001063913708389430907073131936197198212514335271) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001063913708389430907073131936197198212514335271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001063913708389430907073131936197198212514335271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH4)) = q11EdgeS005G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 3 2 q11EdgeS005G027082F01AtanH4 q11EdgeS005G027082F01AtanH3 q11EdgeS005G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50754af74d6e1c82 : q11EdgeS005G027082F01AtanH2 = N3.frac (2118511708577154593583506840205357625604466091260682646679180257159720813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanH2_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 2 4 = q11EdgeS005G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH2 = N3.frac (2118511708577154593583506840205357625604466091260682646679180257159720813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50754af74d6e1c82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH3 = N3.frac (1001063913708389430907073131936197198212514335271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cc39a84fa3b1d33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1443697277543467593201 : Int) * (1001063913708389430907073131936197198212514335271 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1445233246867810589279593075193242750095094433559282462175440754092471 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH3) = N3.frac (-1445233246867810589279593075193242750095094433559282462175440754092471) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1445233246867810589279593075193242750095094433559282462175440754092471 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118511708577154593583506840205357625604466091260682646679180257159720813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH3)) = N3.frac (2118511708577154593583506840205357625604466091260682646679180257159720813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118511708577154593583506840205357625604466091260682646679180257159720813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118511708577154593583506840205357625604466091260682646679180257159720813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH3)) = q11EdgeS005G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 2 3 q11EdgeS005G027082F01AtanH3 q11EdgeS005G027082F01AtanH2 q11EdgeS005G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9cac9e09e9037a8f : q11EdgeS005G027082F01AtanH1 = N3.frac (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanH1_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 1 5 = q11EdgeS005G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH1 = N3.frac (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9cac9e09e9037a8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH2 = N3.frac (2118511708577154593583506840205357625604466091260682646679180257159720813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50754af74d6e1c82
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1443697277543467593201 : Int) * (2118511708577154593583506840205357625604466091260682646679180257159720813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3058489586116798090593115012503078705152079384364612273585944847724649441362555919482216992413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH2) = N3.frac (-3058489586116798090593115012503078705152079384364612273585944847724649441362555919482216992413) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3058489586116798090593115012503078705152079384364612273585944847724649441362555919482216992413 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH2)) = N3.frac (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH2)) = q11EdgeS005G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 1 4 q11EdgeS005G027082F01AtanH2 q11EdgeS005G027082F01AtanH1 q11EdgeS005G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5586a928650e69f5 : q11EdgeS005G027082F01AtanH0 = N3.frac (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanH0_exact : hsum (-q11EdgeS005G027082F01AtanDown ^ 2) 0 6 = q11EdgeS005G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge8 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (-1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F01AtanH0 = N3.frac (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5586a928650e69f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F01AtanH1 = N3.frac (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9cac9e09e9037a8f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1443697277543467593201 : Int) * (3203148784482080784330108767756543748736267359922340992982410208470711186150703784424523675079721 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1541459059907815814732862466098760725357706027369274643477210264197312993541627078815130237042701399385378771224192307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH1) = N3.frac (-1541459059907815814732862466098760725357706027369274643477210264197312993541627078815130237042701399385378771224192307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1541459059907815814732862466098760725357706027369274643477210264197312993541627078815130237042701399385378771224192307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH1)) = N3.frac (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F01AtanDown ^ 2)) * q11EdgeS005G027082F01AtanH1)) = q11EdgeS005G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F01AtanDown ^ 2) 0 5 q11EdgeS005G027082F01AtanH1 q11EdgeS005G027082F01AtanH0 q11EdgeS005G027082F01AtanH1_exact hBridge33
theorem q11EdgeS005G027082F01AtanP0_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d0e16ebb0dad7b2 : q11EdgeS005G027082F01AtanP1 = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP1_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP1 = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d0e16ebb0dad7b2
  have hBridge2 : q11EdgeS005G027082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP0 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1443697277543467593201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1443697277543467593201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP0 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 0 q11EdgeS005G027082F01AtanP0 q11EdgeS005G027082F01AtanP1 q11EdgeS005G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef992c6d6822e479 : q11EdgeS005G027082F01AtanP2 = N3.frac (2084261829186420098179411852213687621426401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP2_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP2 = N3.frac (2084261829186420098179411852213687621426401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef992c6d6822e479
  have hBridge2 : q11EdgeS005G027082F01AtanP1 = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d0e16ebb0dad7b2
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1443697277543467593201 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2084261829186420098179411852213687621426401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP1 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (2084261829186420098179411852213687621426401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2084261829186420098179411852213687621426401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2084261829186420098179411852213687621426401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP1 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 1 q11EdgeS005G027082F01AtanP1 q11EdgeS005G027082F01AtanP2 q11EdgeS005G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_234b2565ed21bc5a : q11EdgeS005G027082F01AtanP3 = N3.frac (3009043128484202581028347055213286322394208295175529590029499601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP3_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP3 = N3.frac (3009043128484202581028347055213286322394208295175529590029499601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_234b2565ed21bc5a
  have hBridge2 : q11EdgeS005G027082F01AtanP2 = N3.frac (2084261829186420098179411852213687621426401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef992c6d6822e479
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2084261829186420098179411852213687621426401 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3009043128484202581028347055213286322394208295175529590029499601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP2 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (3009043128484202581028347055213286322394208295175529590029499601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3009043128484202581028347055213286322394208295175529590029499601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3009043128484202581028347055213286322394208295175529590029499601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP2 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 2 q11EdgeS005G027082F01AtanP2 q11EdgeS005G027082F01AtanP3 q11EdgeS005G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87562e382f3045d1 : q11EdgeS005G027082F01AtanP4 = N3.frac (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP4_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP4 = N3.frac (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_87562e382f3045d1
  have hBridge2 : q11EdgeS005G027082F01AtanP3 = N3.frac (3009043128484202581028347055213286322394208295175529590029499601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_234b2565ed21bc5a
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3009043128484202581028347055213286322394208295175529590029499601 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP3 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP3 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 3 q11EdgeS005G027082F01AtanP3 q11EdgeS005G027082F01AtanP4 q11EdgeS005G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48dba89d92d7fed8 : q11EdgeS005G027082F01AtanP5 = N3.frac (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP5_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP5 = N3.frac (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48dba89d92d7fed8
  have hBridge2 : q11EdgeS005G027082F01AtanP4 = N3.frac (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_87562e382f3045d1
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4344147372603521830622313487483578075513963213664997236279429369760176871745859812801 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP4 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP4 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 4 q11EdgeS005G027082F01AtanP4 q11EdgeS005G027082F01AtanP5 q11EdgeS005G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3a5db84b29ebc32 : q11EdgeS005G027082F01AtanP6 = N3.frac (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanP6_exact : (q11EdgeS005G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G027082F01AtanP6 = N3.frac (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3a5db84b29ebc32
  have hBridge2 : q11EdgeS005G027082F01AtanP5 = N3.frac (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48dba89d92d7fed8
  have hBridge3 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37996016601 : Int) * (-37996016601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1443697277543467593201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F01AtanDown ^ 2) = (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanDown) := pow_two q11EdgeS005G027082F01AtanDown
  have hBridge10 : (q11EdgeS005G027082F01AtanDown ^ 2) = N3.frac (1443697277543467593201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6271633735075312184578772971824985540925629881757670719028505154535691692267111662828321134276307880366001 : Int) * (1443697277543467593201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F01AtanP5 * (q11EdgeS005G027082F01AtanDown ^ 2)) = N3.frac (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F01AtanP5 * (q11EdgeS005G027082F01AtanDown ^ 2)) = q11EdgeS005G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F01AtanDown ^ 2) 5 q11EdgeS005G027082F01AtanP5 q11EdgeS005G027082F01AtanP6 q11EdgeS005G027082F01AtanP5_exact hBridge19
def q11EdgeS005G027082F01AtanSeries : QI := ⟨((-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161 : Rat) / (5005 * 2 ^ 507)), ((-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G027082F01AtanShifted : QI := ⟨((78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871 : Rat) / (477313995361328125 * 2 ^ 507)), ((15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G027082F01AtanPositive : QI := ⟨((47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Rat) / (95462799072265625 * 2 ^ 507)), ((235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082F01AtanValue : QI := ⟨((10103080221 : Rat) / 8589934592), ((646597134145 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08a509b2842c6c7f : q11EdgeS005G027082F01AtanSeries.lo = N3.frac (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e741d835fd5663eb : q11EdgeS005G027082F01AtanSeries.hi = N3.frac (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanSeries_exact : atser q11EdgeS005G027082F01AtanRatio = q11EdgeS005G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082F01AtanRatio q11EdgeS005G027082F01AtanDown q11EdgeS005G027082F01AtanUp q11EdgeS005G027082F01AtanH0 q11EdgeS005G027082F01AtanP6 q11EdgeS005G027082F01AtanSeries
    q11EdgeS005G027082F01AtanDown_exact q11EdgeS005G027082F01AtanUp_exact q11EdgeS005G027082F01AtanH0_exact q11EdgeS005G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01AtanDown = N3.frac (-37996016601) (549755813888) := by simp only [q11EdgeS005G027082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F01AtanUp = N3.frac (-75992033201) (1099511627776) := by simp only [q11EdgeS005G027082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F01AtanH0 = N3.frac (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5586a928650e69f5
  have hBridge7 : q11EdgeS005G027082F01AtanP6 = N3.frac (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3a5db84b29ebc32
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-37996016601 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-37996016601 : Int) * (969323973619252151975822685601439883431807069596899331254768739216417271456149642386432390283321619990089934909935753933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-36830449793384390819678333712744713480378446267832949368481991175682830377990985255655098358369199366565670622320928346281719041733 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) = N3.frac (-36830449793384390819678333712744713480378446267832949368481991175682830377990985255655098358369199366565670622320928346281719041733) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082F01AtanDown) = N3.frac (37996016601) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37996016601) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37996016601 : Int) * (9054340549077997282240873898851664560990218996326858348497852498173935104685885996928367258641481755802704795738257406459159201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) = N3.frac (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat)) = N3.frac (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-36830449793384390819678333712744713480378446267832949368481991175682830377990985255655098358369199366565670622320928346281719041733 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) - (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat))) = N3.frac (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-36830449793384390819678333712744713480378446267832949368481991175682830377990985255655098358369199366565670622320928346281719041733 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (344028873813875039979857127141515441495867737983060867831699846933466160423141597229683677367166601500718199499573142466633417629697895801 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144707165535538559394581212232550603064986186064028570897067308284101688593271820691638513409287756374303001636680772685087692557192151745995822336119856391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) + (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat))) = N3.frac (-144707165535538559394581212232550603064986186064028570897067308284101688593271820691638513409287756374303001636680772685087692557192151745995822336119856391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-75992033201 : Int) * 549755813888 - (-37996016601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082F01AtanUp - q11EdgeS005G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-144707165535538559394581212232550603064986186064028570897067308284101688593271820691638513409287756374303001636680772685087692557192151745995822336119856391 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) + (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F01AtanUp - q11EdgeS005G027082F01AtanDown)) = N3.frac (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082F01AtanSeries.lo = N3.frac (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a509b2842c6c7f
  have hBridge53 : q11EdgeS005G027082F01AtanSeries.hi = N3.frac (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e741d835fd5663eb
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) - (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat))) = q11EdgeS005G027082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082F01AtanDown * q11EdgeS005G027082F01AtanH0) + (((-q11EdgeS005G027082F01AtanDown) * q11EdgeS005G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F01AtanUp - q11EdgeS005G027082F01AtanDown)) = q11EdgeS005G027082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_db8ae1861ef1401d : q11EdgeS005G027082F01AtanShifted.lo = N3.frac (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cefaf0ece6a5454c : q11EdgeS005G027082F01AtanShifted.hi = N3.frac (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanShifted_exact : atanS q11EdgeS005G027082F01AtanReduced = q11EdgeS005G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082F01AtanReduced q11EdgeS005G027082F01AtanRatio q11EdgeS005G027082F01AtanIndex q11EdgeS005G027082F01AtanSeries q11EdgeS005G027082F01AtanShifted
    q11EdgeS005G027082F01AtanIndex_exact q11EdgeS005G027082F01AtanRatio_exact q11EdgeS005G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F01AtanSeries.lo = N3.frac (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a509b2842c6c7f
  have hBridge9 : q11EdgeS005G027082F01AtanSeries.hi = N3.frac (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e741d835fd5663eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-144707165535538824296814048916331387554974085030918522715225555240969919002153959460582039228317623230734574354963928238101307228511851053727397203499623161 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G027082F01AtanSeries.lo) = N3.frac (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-144707165533631289925058319029661822042633305526886025278898585065101434615863985541151095571311421896051930187015863775143522617300584714956413416691391751 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G027082F01AtanSeries.hi) = N3.frac (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082F01AtanShifted.lo = N3.frac (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8ae1861ef1401d
  have hBridge21 : q11EdgeS005G027082F01AtanShifted.hi = N3.frac (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cefaf0ece6a5454c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G027082F01AtanSeries.lo) = q11EdgeS005G027082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G027082F01AtanSeries.hi) = q11EdgeS005G027082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2f48a952e51bda4f : q11EdgeS005G027082F01AtanPositive.lo = N3.frac (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c17f34adcfa39699 : q11EdgeS005G027082F01AtanPositive.hi = N3.frac (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F01AtanPositive_exact : atanP q11EdgeS005G027082F01AtanMagnitude = q11EdgeS005G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082F01AtanMagnitude q11EdgeS005G027082F01AtanReduced q11EdgeS005G027082F01AtanShifted q11EdgeS005G027082F01AtanPositive
    q11EdgeS005G027082F01AtanReduced_exact q11EdgeS005G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01AtanMagnitude = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (21694757996078744362861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082F01AtanShifted.lo = N3.frac (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8ae1861ef1401d
  have hBridge24 : q11EdgeS005G027082F01AtanShifted.hi = N3.frac (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cefaf0ece6a5454c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (15785064480702139679286594517815644518544389810833623431554267855204731167757751654049524428804913696165966774118844304836668088115172675143593736401507931268874105544277 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F01AtanShifted.hi) = N3.frac (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (78925322403328781742432423764223166798964889065058302460772453192778806308280282995066037708338944163515393875792153605196549911655618546286212783527907523985277396854871 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F01AtanShifted.lo) = N3.frac (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082F01AtanPositive.lo = N3.frac (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f48a952e51bda4f
  have hBridge46 : q11EdgeS005G027082F01AtanPositive.hi = N3.frac (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c17f34adcfa39699
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F01AtanShifted.hi) = q11EdgeS005G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F01AtanShifted.lo) = q11EdgeS005G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082F01AtanValue_exact : atanI q11EdgeS005G027082F01AtanArgument = q11EdgeS005G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082F01AtanArgument q11EdgeS005G027082F01AtanMagnitude q11EdgeS005G027082F01AtanPositive q11EdgeS005G027082F01AtanValue
    q11EdgeS005G027082F01AtanMagnitude_exact q11EdgeS005G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01AtanArgument = N3.frac (21694757996078744362861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (21694757996078744362861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F01AtanPositive.lo = N3.frac (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f48a952e51bda4f
  have hBridge10 : q11EdgeS005G027082F01AtanPositive.hi = N3.frac (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c17f34adcfa39699
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1293194268288 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17734624697356218191143652429239279844641188422108229659050065646451054246292106252495676181651088115616893793077744927704917871806485754966332189878434839329442986196992 rfl
  have hInt13 : (47044180795069607635093203192322697649775469167931368316188197223659790192335297533799341531752506419629054997793734618802191545835923503803627867273120280925909205361067 : Int) * 1099511627776 < ((1293194268288 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22263715128132527071102476556654601397654449860229512702678140645836908768857786684981781855680821812459736709994613850129877950977099187006102577174365160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS005G027082F01AtanPositive.lo) = N3.frac (1293194268288) 1099511627776 := root129_rdn_cert (1293194268288 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1293194268290 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88700901818510178704752392225352992310816879091698653604898638396995746557621099687546859762753702500738554511265659076848580557297362706233834218970401841973199995142143 rfl
  have hInt17 : (235220903975529954830466523282105762674190559053414003308997263158602244051228168101485491169826903738896651434704038761199664020676671317895765130414823160537950026848169 : Int) * 1099511627776 ≤ (1293194268290 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111290797308933547606478252704116413900661312319990058203742393064444068518128364999840430423905847139644598004096134812325398556620562003628339616293598158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS005G027082F01AtanPositive.hi) = N3.frac (1293194268290) 1099511627776 := root129_rup_cert (1293194268290 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082F01AtanValue.lo = N3.frac (10103080221) (8589934592) := by simp only [q11EdgeS005G027082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082F01AtanValue.hi = N3.frac (646597134145) (549755813888) := by simp only [q11EdgeS005G027082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1293194268288 : Int) * 8589934592 = (10103080221 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082F01AtanPositive.lo) = q11EdgeS005G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1293194268290 : Int) * 549755813888 = (646597134145 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082F01AtanPositive.hi) = q11EdgeS005G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082F01 : EV := ⟨⟨((50736497765 : Rat) / 1099511627776), ((50736497857 : Rat) / 1099511627776)⟩, ⟨((148239178369 : Rat) / 274877906944), ((1185913427065 : Rat) / 2199023255552)⟩, ⟨((10103080221 : Rat) / 8589934592), ((646597134145 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G027082F01AtU_exact : edge q11EdgeS005G027082F01U q11EdgeS005G027082Y = q11EdgeS005G027082F01 := by
  refine q11Edge082_exact q11EdgeS005G027082F01U q11EdgeS005G027082Y q11EdgeS005G027082F01LogArgument q11EdgeS005G027082F01AtanArgument q11EdgeS005G027082F01LogValue q11EdgeS005G027082F01AtanValue q11EdgeS005G027082F01
    q11EdgeS005G027082F01LogArgument_exact q11EdgeS005G027082F01AtanArgument_exact q11EdgeS005G027082F01LogValue_exact q11EdgeS005G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F01U = N3.frac (21694757996078744362861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (21694757996078744362861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082F01LogValue.lo = N3.frac (148239178369) (137438953472) := by simp only [q11EdgeS005G027082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082F01LogValue.hi = N3.frac (1185913427065) (1099511627776) := by simp only [q11EdgeS005G027082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (148239178369 : Int) * (274877906944 : Int) = (148239178369 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) = N3.frac (148239178369) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1185913427065 : Int) * (2199023255552 : Int) = (1185913427065 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) = N3.frac (1185913427065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082F01AtanValue.lo = N3.frac (10103080221) (8589934592) := by simp only [q11EdgeS005G027082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082F01AtanValue.hi = N3.frac (646597134145) (549755813888) := by simp only [q11EdgeS005G027082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((148239178369 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-126638728575 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (-126638728575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21694757996078744362861 : Int) * (-126638728575 : Int) * (150688060409021929467206120243200 : Int) = (-109895862774629080867806619578123 : Int) * 13704999256244439445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (-109895862774629080867806619578123) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (367890772482963694988296192 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (10103080221 : Int) * (367890772482963694988296192 : Int) = (285276609902388711070546875 : Int) * 2740999851248887889 * 8589934592 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.lo) = N3.frac (285276609902388711070546875) (367890772482963694988296192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (367890772482963694988296192 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-109895862774629080867806619578123 : Int) * 367890772482963694988296192 + (285276609902388711070546875 : Int) * 150688060409021929467206120243200) * (150688060409021929467206120243200 : Int) = (6953436641389335186689380421877 : Int) * 150688060409021929467206120243200 * 367890772482963694988296192 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.lo)) = N3.frac (6953436641389335186689380421877) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1185913427065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1013109828487 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1013109828487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (21694757996078744362861 : Int) * (-1013109828487 : Int) * (30137612081804385893441224048640000 : Int) = (-21979172552474308520004425802621307 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (-21979172552474308520004425802621307) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (646597134145 : Int) * (23545009438909676479250956288 : Int) = (18257703033781114106033984375 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.hi) = N3.frac (18257703033781114106033984375) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-21979172552474308520004425802621307 : Int) * 23545009438909676479250956288 + (18257703033781114106033984375 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (1390687330765517535719074197378693 : Int) * 30137612081804385893441224048640000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.hi)) = N3.frac (1390687330765517535719074197378693) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (150688060409021929467206120243200 : Nat) := by decide +kernel
  have hInt79 : (50736497765 : Int) * 150688060409021929467206120243200 ≤ (6953436641389335186689380421877 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6953436641389335186689380421877 : Int) * 1099511627776 < ((50736497765 : Int)+1) * 150688060409021929467206120243200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.lo))) = N3.frac (50736497765) 1099511627776 := root129_rdn_cert (50736497765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt83 : ((50736497857 : Int)-1) * 30137612081804385893441224048640000 < (1390687330765517535719074197378693 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1390687330765517535719074197378693 : Int) * 1099511627776 ≤ (50736497857 : Int) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.hi))) = N3.frac (50736497857) 1099511627776 := root129_rup_cert (50736497857 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082F01.g.lo = N3.frac (50736497765) (1099511627776) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (50736497765 : Int) * 1099511627776 = (50736497765 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.lo))) = q11EdgeS005G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082F01.g.hi = N3.frac (50736497857) (1099511627776) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (50736497857 : Int) * 1099511627776 = (50736497857 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F01AtanValue.hi))) = q11EdgeS005G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082F01.l.lo = N3.frac (148239178369) (274877906944) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (148239178369 : Int) * 274877906944 = (148239178369 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.lo) = q11EdgeS005G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082F01.l.hi = N3.frac (1185913427065) (2199023255552) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1185913427065 : Int) * 2199023255552 = (1185913427065 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F01LogValue.hi) = q11EdgeS005G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082F01.a.lo = N3.frac (10103080221) (8589934592) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (10103080221 : Int) * 8589934592 = (10103080221 : Int) * 8589934592 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082F01AtanValue.lo = q11EdgeS005G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082F01.a.hi = N3.frac (646597134145) (549755813888) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (646597134145 : Int) * 549755813888 = (646597134145 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082F01AtanValue.hi = q11EdgeS005G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082F01_exact : edge (q11EdgeS005G027082X + frequencyEdge 1) q11EdgeS005G027082Y = q11EdgeS005G027082F01 := by
  rw [q11EdgeS005G027082F01U_exact]
  exact q11EdgeS005G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
