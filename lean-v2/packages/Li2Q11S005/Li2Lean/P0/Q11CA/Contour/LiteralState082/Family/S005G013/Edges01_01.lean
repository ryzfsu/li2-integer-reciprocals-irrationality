/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G013.Coordinates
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

def q11EdgeS005G013082P01U : Rat := ((43911966126143903903 : Rat) / 106540787078933922500)
def q11EdgeS005G013082P01LogArgument : Rat := ((15751029724947882427248031712889298633409 : Rat) / 11350939311398733454524579121236006250000)
def q11EdgeS005G013082P01AtanArgument : Rat := ((43911966126143903903 : Rat) / 117570272415625000000)
theorem q11EdgeS005G013082P01U_exact : q11EdgeS005G013082X - pinnedEdge 1 = q11EdgeS005G013082P01U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (12 : Int) * 213081574157867845000) * (106540787078933922500 : Int) = (43911966126143903903 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 1) = N3.frac (43911966126143903903) (106540787078933922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P01U = N3.frac (43911966126143903903) (106540787078933922500) := by simp only [q11EdgeS005G013082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (43911966126143903903 : Int) * 106540787078933922500 = (43911966126143903903 : Int) * 106540787078933922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 1) = q11EdgeS005G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P01LogArgument_exact : q11EdgeS005G013082P01U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P01LogArgument := by
  have hBridge1 : q11EdgeS005G013082P01U = N3.frac (43911966126143903903) (106540787078933922500) := by simp only [q11EdgeS005G013082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43911966126143903903 : Int) * (43911966126143903903 : Int) * (11350939311398733454524579121236006250000 : Int) = (1928260769063609654503891087889298633409 : Int) * 106540787078933922500 * 106540787078933922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01U * q11EdgeS005G013082P01U) = N3.frac (1928260769063609654503891087889298633409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01U ^ 2) = (q11EdgeS005G013082P01U * q11EdgeS005G013082P01U) := pow_two q11EdgeS005G013082P01U
  have hBridge8 : (q11EdgeS005G013082P01U ^ 2) = N3.frac (1928260769063609654503891087889298633409) (11350939311398733454524579121236006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1928260769063609654503891087889298633409 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 11350939311398733454524579121236006250000) * (11350939311398733454524579121236006250000 : Int) = (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P01U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P01LogArgument = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 = (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P01U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P01AtanArgument_exact : q11EdgeS005G013082P01U / q11EdgeS005G013082Y = q11EdgeS005G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P01U = N3.frac (43911966126143903903) (106540787078933922500) := by simp only [q11EdgeS005G013082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43911966126143903903 : Int) * 42616314831573569 * (117570272415625000000 : Int) = (43911966126143903903 : Int) * 106540787078933922500 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01U / q11EdgeS005G013082Y) = N3.frac (43911966126143903903) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P01AtanArgument = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43911966126143903903 : Int) * 117570272415625000000 = (43911966126143903903 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P01U / q11EdgeS005G013082Y) = q11EdgeS005G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P01LogK : Int := 1
def q11EdgeS005G013082P01LogDown : Rat := ((381431876625 : Rat) / 549755813888)
def q11EdgeS005G013082P01LogUp : Rat := ((762863753251 : Rat) / 1099511627776)
def q11EdgeS005G013082P01LogY : Rat := ((-168323937263 : Rat) / 931187690513)
theorem q11EdgeS005G013082P01LogK_exact : logRed q11EdgeS005G013082P01LogArgument = q11EdgeS005G013082P01LogK := by
  have hBridge1 : q11EdgeS005G013082P01LogArgument = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11350939311398733454524579121236006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5468657432824573513698314339246327857489 : Int) * 15751029724947882427248031712889298633409 + (-7588533725440445419889874184977427187617 : Int) * 11350939311398733454524579121236006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P01LogArgument.num = (15751029724947882427248031712889298633409 : Int) ∧ q11EdgeS005G013082P01LogArgument.den = (11350939311398733454524579121236006250000 : Nat) := N3.canonical hInt2 (5468657432824573513698314339246327857489) (-7588533725440445419889874184977427187617) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 15751029724947882427248031712889298633409 := by decide +kernel
  have hInt6 : (15751029724947882427248031712889298633409 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 15751029724947882427248031712889298633409 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11350939311398733454524579121236006250000 := by decide +kernel
  have hInt9 : (11350939311398733454524579121236006250000 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 11350939311398733454524579121236006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15751029724947882427248031712889298633409 : Int) * 1 * (11350939311398733454524579121236006250000 : Int) = (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P01LogArgument / pow2z (0 : Int)) = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (11350939311398733454524579121236006250000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 11350939311398733454524579121236006250000 < (15751029724947882427248031712889298633409 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 133 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15751029724947882427248031712889298633409 : Int) - (Nat.log2 11350939311398733454524579121236006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082P01LogArgument (0) he hBridge42
theorem q11EdgeS005G013082P01LogDown_exact : rdn (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK) = q11EdgeS005G013082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogArgument = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22701878622797466909049158242472012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15751029724947882427248031712889298633409 : Int) * 1 * (22701878622797466909049158242472012500000 : Int) = (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK) = N3.frac (15751029724947882427248031712889298633409) (22701878622797466909049158242472012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22701878622797466909049158242472012500000 : Nat) := by decide +kernel
  have hInt17 : (762863753250 : Int) * 22701878622797466909049158242472012500000 ≤ (15751029724947882427248031712889298633409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15751029724947882427248031712889298633409 : Int) * 1099511627776 < ((762863753250 : Int)+1) * 22701878622797466909049158242472012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK)) = N3.frac (762863753250) 1099511627776 := root129_rdn_cert (762863753250 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P01LogDown = N3.frac (381431876625) (549755813888) := by simp only [q11EdgeS005G013082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762863753250 : Int) * 549755813888 = (381431876625 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK)) = q11EdgeS005G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P01LogUp_exact : rup (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK) = q11EdgeS005G013082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogArgument = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11350939311398733454524579121236006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22701878622797466909049158242472012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15751029724947882427248031712889298633409 : Int) * 1 * (22701878622797466909049158242472012500000 : Int) = (15751029724947882427248031712889298633409 : Int) * 11350939311398733454524579121236006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK) = N3.frac (15751029724947882427248031712889298633409) (22701878622797466909049158242472012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22701878622797466909049158242472012500000 : Nat) := by decide +kernel
  have hInt17 : ((762863753251 : Int)-1) * 22701878622797466909049158242472012500000 < (15751029724947882427248031712889298633409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15751029724947882427248031712889298633409 : Int) * 1099511627776 ≤ (762863753251 : Int) * 22701878622797466909049158242472012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK)) = N3.frac (762863753251) 1099511627776 := root129_rup_cert (762863753251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P01LogUp = N3.frac (762863753251) (1099511627776) := by simp only [q11EdgeS005G013082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762863753251 : Int) * 1099511627776 = (762863753251 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P01LogArgument / pow2z q11EdgeS005G013082P01LogK)) = q11EdgeS005G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P01LogY_exact : logCoordinate q11EdgeS005G013082P01LogDown = q11EdgeS005G013082P01LogY := by
  have hBridge1 : q11EdgeS005G013082P01LogDown = N3.frac (381431876625) (549755813888) := by simp only [q11EdgeS005G013082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((381431876625 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-168323937263 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P01LogDown - (1 : Rat)) = N3.frac (-168323937263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((381431876625 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (931187690513 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P01LogDown + (1 : Rat)) = N3.frac (931187690513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-168323937263 : Int) * 549755813888 * (931187690513 : Int) = (-168323937263 : Int) * 549755813888 * (931187690513 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P01LogDown - (1 : Rat)) / (q11EdgeS005G013082P01LogDown + (1 : Rat))) = N3.frac (-168323937263) (931187690513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P01LogDown = ((q11EdgeS005G013082P01LogDown - (1 : Rat)) / (q11EdgeS005G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P01LogDown = N3.frac (-168323937263) (931187690513) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-168323937263 : Int) * 931187690513 = (-168323937263 : Int) * 931187690513 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P01LogDown = q11EdgeS005G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P01LogH0 : Rat := ((1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292 : Rat) / 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785)
def q11EdgeS005G013082P01LogH1 : Rat := ((666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003 : Rat) / 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265)
def q11EdgeS005G013082P01LogH2 : Rat := ((462630921249516054830796633945213097616103179194025477897770349588458007392 : Rat) / 2259053920482045756785855698421227617598952521339055543960605581156163678185)
def q11EdgeS005G013082P01LogH3 : Rat := ((76378477864053989260549678102988429309462939068079 : Rat) / 521053287095385025154589956544093368649958186294773)
def q11EdgeS005G013082P01LogH4 : Rat := ((9793212195293746611615380 : Rat) / 85843940981330532350113731)
def q11EdgeS005G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P01LogP1 : Rat := ((28332947855718359931169 : Rat) / 867110514962934670203169)
def q11EdgeS005G013082P01LogP2 : Rat := ((802755934194855609967381373375699130417706561 : Rat) / 751880645159285750583823891117017847979737642561)
def q11EdgeS005G013082P01LogP3 : Rat := ((22744442024411323104093757472162030380007064278008493494378799699809 : Rat) / 651963613414731820140218094782461072900130597789049219036249806971475809)
def q11EdgeS005G013082P01LogP4 : Rat := ((644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721 : Rat) / 565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721)
def q11EdgeS005G013082P01LogP5 : Rat := ((18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849 : Rat) / 490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849)
def q11EdgeS005G013082P01LogP6 : Rat := ((517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481 : Rat) / 425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481)
theorem q11EdgeS005G013082P01LogH6_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 6 0 = q11EdgeS005G013082P01LogH6 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P01LogH5_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 5 1 = q11EdgeS005G013082P01LogH5 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 867110514962934670203169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH6)) = q11EdgeS005G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 5 0 q11EdgeS005G013082P01LogH6 q11EdgeS005G013082P01LogH5 q11EdgeS005G013082P01LogH6_exact hBridge32
theorem q11EdgeS005G013082P01LogH4_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 4 2 = q11EdgeS005G013082P01LogH4 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH4 = N3.frac (9793212195293746611615380) (85843940981330532350113731) := by simp only [q11EdgeS005G013082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9538215664592281372234859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (1 : Int) * (9538215664592281372234859 : Int) = (28332947855718359931169 : Int) * 867110514962934670203169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH5) = N3.frac (28332947855718359931169) (9538215664592281372234859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9538215664592281372234859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85843940981330532350113731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9538215664592281372234859 + (28332947855718359931169 : Int) * 9) * (85843940981330532350113731 : Int) = (9793212195293746611615380 : Int) * 9 * 9538215664592281372234859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH5)) = N3.frac (9793212195293746611615380) (85843940981330532350113731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85843940981330532350113731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85843940981330532350113731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9793212195293746611615380 : Int) * 85843940981330532350113731 = (9793212195293746611615380 : Int) * 85843940981330532350113731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH5)) = q11EdgeS005G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 4 1 q11EdgeS005G013082P01LogH5 q11EdgeS005G013082P01LogH4 q11EdgeS005G013082P01LogH5_exact hBridge32
theorem q11EdgeS005G013082P01LogH3_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 3 3 = q11EdgeS005G013082P01LogH3 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH3 = N3.frac (76378477864053989260549678102988429309462939068079) (521053287095385025154589956544093368649958186294773) := by simp only [q11EdgeS005G013082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH4 = N3.frac (9793212195293746611615380) (85843940981330532350113731) := by simp only [q11EdgeS005G013082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85843940981330532350113731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74436183870769289307798565220584766949994026613539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (9793212195293746611615380 : Int) * (74436183870769289307798565220584766949994026613539 : Int) = (277470570469242850393016126057666051352701779220 : Int) * 867110514962934670203169 * 85843940981330532350113731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH4) = N3.frac (277470570469242850393016126057666051352701779220) (74436183870769289307798565220584766949994026613539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74436183870769289307798565220584766949994026613539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (521053287095385025154589956544093368649958186294773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74436183870769289307798565220584766949994026613539 + (277470570469242850393016126057666051352701779220 : Int) * 7) * (521053287095385025154589956544093368649958186294773 : Int) = (76378477864053989260549678102988429309462939068079 : Int) * 7 * 74436183870769289307798565220584766949994026613539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH4)) = N3.frac (76378477864053989260549678102988429309462939068079) (521053287095385025154589956544093368649958186294773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521053287095385025154589956544093368649958186294773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (521053287095385025154589956544093368649958186294773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76378477864053989260549678102988429309462939068079 : Int) * 521053287095385025154589956544093368649958186294773 = (76378477864053989260549678102988429309462939068079 : Int) * 521053287095385025154589956544093368649958186294773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH4)) = q11EdgeS005G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 3 2 q11EdgeS005G013082P01LogH4 q11EdgeS005G013082P01LogH3 q11EdgeS005G013082P01LogH4_exact hBridge32
theorem q11EdgeS005G013082P01LogH2_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 2 4 = q11EdgeS005G013082P01LogH2 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH2 = N3.frac (462630921249516054830796633945213097616103179194025477897770349588458007392) (2259053920482045756785855698421227617598952521339055543960605581156163678185) := by simp only [q11EdgeS005G013082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH3 = N3.frac (76378477864053989260549678102988429309462939068079) (521053287095385025154589956544093368649958186294773) := by simp only [q11EdgeS005G013082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (521053287095385025154589956544093368649958186294773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (451810784096409151357171139684245523519790504267811108792121116231232735637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (76378477864053989260549678102988429309462939068079 : Int) * (451810784096409151357171139684245523519790504267811108792121116231232735637 : Int) = (2164027430621380694725098852193514819262534985242873821129846671445054351 : Int) * 867110514962934670203169 * 521053287095385025154589956544093368649958186294773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH3) = N3.frac (2164027430621380694725098852193514819262534985242873821129846671445054351) (451810784096409151357171139684245523519790504267811108792121116231232735637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (451810784096409151357171139684245523519790504267811108792121116231232735637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2259053920482045756785855698421227617598952521339055543960605581156163678185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 451810784096409151357171139684245523519790504267811108792121116231232735637 + (2164027430621380694725098852193514819262534985242873821129846671445054351 : Int) * 5) * (2259053920482045756785855698421227617598952521339055543960605581156163678185 : Int) = (462630921249516054830796633945213097616103179194025477897770349588458007392 : Int) * 5 * 451810784096409151357171139684245523519790504267811108792121116231232735637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH3)) = N3.frac (462630921249516054830796633945213097616103179194025477897770349588458007392) (2259053920482045756785855698421227617598952521339055543960605581156163678185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2259053920482045756785855698421227617598952521339055543960605581156163678185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2259053920482045756785855698421227617598952521339055543960605581156163678185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (462630921249516054830796633945213097616103179194025477897770349588458007392 : Int) * 2259053920482045756785855698421227617598952521339055543960605581156163678185 = (462630921249516054830796633945213097616103179194025477897770349588458007392 : Int) * 2259053920482045756785855698421227617598952521339055543960605581156163678185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH3)) = q11EdgeS005G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 2 3 q11EdgeS005G013082P01LogH3 q11EdgeS005G013082P01LogH2 q11EdgeS005G013082P01LogH3_exact hBridge32
theorem q11EdgeS005G013082P01LogH1_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 1 5 = q11EdgeS005G013082P01LogH1 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH1 = N3.frac (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003) (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265) := by simp only [q11EdgeS005G013082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH2 = N3.frac (462630921249516054830796633945213097616103179194025477897770349588458007392) (2259053920482045756785855698421227617598952521339055543960605581156163678185) := by simp only [q11EdgeS005G013082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2259053920482045756785855698421227617598952521339055543960605581156163678185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (462630921249516054830796633945213097616103179194025477897770349588458007392 : Int) * (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) = (13107697768205485342251735290302057121522396354124585950610804550853576072443674305826964013201248 : Int) * 867110514962934670203169 * 2259053920482045756785855698421227617598952521339055543960605581156163678185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH2) = N3.frac (13107697768205485342251735290302057121522396354124585950610804550853576072443674305826964013201248) (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 + (13107697768205485342251735290302057121522396354124585950610804550853576072443674305826964013201248 : Int) * 3) * (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) = (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003 : Int) * 3 * 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH2)) = N3.frac (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003) (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003 : Int) * 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 = (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003 : Int) * 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH2)) = q11EdgeS005G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 1 4 q11EdgeS005G013082P01LogH2 q11EdgeS005G013082P01LogH1 q11EdgeS005G013082P01LogH2_exact hBridge32
theorem q11EdgeS005G013082P01LogH0_exact : hsum (q11EdgeS005G013082P01LogY ^ 2) 0 6 = q11EdgeS005G013082P01LogH0 := by
  have hBridge1 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge8 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P01LogH0 = N3.frac (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292) (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785) := by simp only [q11EdgeS005G013082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P01LogH1 = N3.frac (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003) (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265) := by simp only [q11EdgeS005G013082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28332947855718359931169 : Int) * (666057500540946540618470742054890270453026736347451370390438569341153777859385975081485561440924003 : Int) * (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) = (18871372431736741647928961521669154885445045076155656920190858852625961868953870415844172613461238357099833052254839949507 : Int) * 867110514962934670203169 * 1958849408318223165828657020293764639994513019979980353319483294370900605360826902326975792283168265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH1) = N3.frac (18871372431736741647928961521669154885445045076155656920190858852625961868953870415844172613461238357099833052254839949507) (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 + (18871372431736741647928961521669154885445045076155656920190858852625961868953870415844172613461238357099833052254839949507 : Int) * 1) * (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) = (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292 : Int) * 1 * 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH1)) = N3.frac (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292) (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292 : Int) * 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 = (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292 : Int) * 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P01LogY ^ 2) * q11EdgeS005G013082P01LogH1)) = q11EdgeS005G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 0 5 q11EdgeS005G013082P01LogH1 q11EdgeS005G013082P01LogH0 q11EdgeS005G013082P01LogH1_exact hBridge32
theorem q11EdgeS005G013082P01LogP0_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P01LogP0 := by
  have hBridge1 : q11EdgeS005G013082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P01LogP1_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P01LogP1 := by
  have hBridge1 : q11EdgeS005G013082P01LogP1 = N3.frac (28332947855718359931169) (867110514962934670203169) := by simp only [q11EdgeS005G013082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28332947855718359931169 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 1 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP0 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28332947855718359931169 : Int) * 867110514962934670203169 = (28332947855718359931169 : Int) * 867110514962934670203169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP0 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 0 q11EdgeS005G013082P01LogP0 q11EdgeS005G013082P01LogP1 q11EdgeS005G013082P01LogP0_exact hBridge19
theorem q11EdgeS005G013082P01LogP2_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P01LogP2 := by
  have hBridge1 : q11EdgeS005G013082P01LogP2 = N3.frac (802755934194855609967381373375699130417706561) (751880645159285750583823891117017847979737642561) := by simp only [q11EdgeS005G013082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP1 = N3.frac (28332947855718359931169) (867110514962934670203169) := by simp only [q11EdgeS005G013082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (751880645159285750583823891117017847979737642561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28332947855718359931169 : Int) * (28332947855718359931169 : Int) * (751880645159285750583823891117017847979737642561 : Int) = (802755934194855609967381373375699130417706561 : Int) * 867110514962934670203169 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP1 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (802755934194855609967381373375699130417706561) (751880645159285750583823891117017847979737642561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751880645159285750583823891117017847979737642561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (751880645159285750583823891117017847979737642561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (802755934194855609967381373375699130417706561 : Int) * 751880645159285750583823891117017847979737642561 = (802755934194855609967381373375699130417706561 : Int) * 751880645159285750583823891117017847979737642561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP1 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 1 q11EdgeS005G013082P01LogP1 q11EdgeS005G013082P01LogP2 q11EdgeS005G013082P01LogP1_exact hBridge19
theorem q11EdgeS005G013082P01LogP3_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P01LogP3 := by
  have hBridge1 : q11EdgeS005G013082P01LogP3 = N3.frac (22744442024411323104093757472162030380007064278008493494378799699809) (651963613414731820140218094782461072900130597789049219036249806971475809) := by simp only [q11EdgeS005G013082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP2 = N3.frac (802755934194855609967381373375699130417706561) (751880645159285750583823891117017847979737642561) := by simp only [q11EdgeS005G013082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (751880645159285750583823891117017847979737642561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (651963613414731820140218094782461072900130597789049219036249806971475809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (802755934194855609967381373375699130417706561 : Int) * (28332947855718359931169 : Int) * (651963613414731820140218094782461072900130597789049219036249806971475809 : Int) = (22744442024411323104093757472162030380007064278008493494378799699809 : Int) * 751880645159285750583823891117017847979737642561 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP2 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (22744442024411323104093757472162030380007064278008493494378799699809) (651963613414731820140218094782461072900130597789049219036249806971475809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651963613414731820140218094782461072900130597789049219036249806971475809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (651963613414731820140218094782461072900130597789049219036249806971475809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22744442024411323104093757472162030380007064278008493494378799699809 : Int) * 651963613414731820140218094782461072900130597789049219036249806971475809 = (22744442024411323104093757472162030380007064278008493494378799699809 : Int) * 651963613414731820140218094782461072900130597789049219036249806971475809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP2 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 2 q11EdgeS005G013082P01LogP2 q11EdgeS005G013082P01LogP3 q11EdgeS005G013082P01LogP2_exact hBridge19
theorem q11EdgeS005G013082P01LogP4_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P01LogP4 := by
  have hBridge1 : q11EdgeS005G013082P01LogP4 = N3.frac (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721) (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721) := by simp only [q11EdgeS005G013082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP3 = N3.frac (22744442024411323104093757472162030380007064278008493494378799699809) (651963613414731820140218094782461072900130597789049219036249806971475809) := by simp only [q11EdgeS005G013082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (651963613414731820140218094782461072900130597789049219036249806971475809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22744442024411323104093757472162030380007064278008493494378799699809 : Int) * (28332947855718359931169 : Int) * (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 : Int) = (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721 : Int) * 651963613414731820140218094782461072900130597789049219036249806971475809 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP3 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721) (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721 : Int) * 565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 = (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721 : Int) * 565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP3 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 3 q11EdgeS005G013082P01LogP3 q11EdgeS005G013082P01LogP4 q11EdgeS005G013082P01LogP3_exact hBridge19
theorem q11EdgeS005G013082P01LogP5_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P01LogP5 := by
  have hBridge1 : q11EdgeS005G013082P01LogP5 = N3.frac (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849) (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849) := by simp only [q11EdgeS005G013082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP4 = N3.frac (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721) (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721) := by simp only [q11EdgeS005G013082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (644417089885055350386978596572584431907490882297845031031825207579197389300462631102446721 : Int) * (28332947855718359931169 : Int) * (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 : Int) = (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849 : Int) * 565324504565143770801921217977998453100869558435780765748768627524069438776573420584985798638721 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP4 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849) (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849 : Int) * 490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 = (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849 : Int) * 490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP4 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 4 q11EdgeS005G013082P01LogP4 q11EdgeS005G013082P01LogP5 q11EdgeS005G013082P01LogP4_exact hBridge19
theorem q11EdgeS005G013082P01LogP6_exact : (q11EdgeS005G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P01LogP6 := by
  have hBridge1 : q11EdgeS005G013082P01LogP6 = N3.frac (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481) (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481) := by simp only [q11EdgeS005G013082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P01LogP5 = N3.frac (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849) (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849) := by simp only [q11EdgeS005G013082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge10 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge9.trans hBridge8
  have hInt11 : (490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18258235805047044602636974295317861553967495323850291960678535488865001038967174028095868941747343720085049746849 : Int) * (28332947855718359931169 : Int) * (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 : Int) = (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481 : Int) * 490198822274647726945158724216107617529197436294771168463183194655947362076900405253027810828894018866288235080700306849 * 867110514962934670203169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P01LogP5 * (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481) (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481 : Int) * 425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 = (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481 : Int) * 425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P01LogP5 * (q11EdgeS005G013082P01LogY ^ 2)) = q11EdgeS005G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01LogY ^ 2) 5 q11EdgeS005G013082P01LogP5 q11EdgeS005G013082P01LogP6 q11EdgeS005G013082P01LogP5_exact hBridge19
def q11EdgeS005G013082P01LogPositive : QI := ⟨((360205773843 : Rat) / 1099511627776), ((180102887423 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P01LogPositive_exact : logPos q11EdgeS005G013082P01LogArgument q11EdgeS005G013082P01LogK = q11EdgeS005G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P01LogArgument q11EdgeS005G013082P01LogK q11EdgeS005G013082P01LogDown q11EdgeS005G013082P01LogUp q11EdgeS005G013082P01LogY q11EdgeS005G013082P01LogH0 q11EdgeS005G013082P01LogP6 q11EdgeS005G013082P01LogPositive
    q11EdgeS005G013082P01LogDown_exact q11EdgeS005G013082P01LogUp_exact q11EdgeS005G013082P01LogY_exact q11EdgeS005G013082P01LogH0_exact q11EdgeS005G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01LogDown = N3.frac (381431876625) (549755813888) := by simp only [q11EdgeS005G013082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P01LogUp = N3.frac (762863753251) (1099511627776) := by simp only [q11EdgeS005G013082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P01LogY = N3.frac (-168323937263) (931187690513) := by simp only [q11EdgeS005G013082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P01LogH0 = N3.frac (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292) (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785) := by simp only [q11EdgeS005G013082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P01LogP6 = N3.frac (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481) (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481) := by simp only [q11EdgeS005G013082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (381431876625 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (931187690513 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-168323937263 : Int) * 1 < (0 : Int) * 931187690513 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082P01LogY) = N3.frac (168323937263) (931187690513) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-168323937263) (931187690513))
  have hInt18 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-168323937263 : Int) * (1717410291613391115512903940930482049624114161837537755645120628335483571465413774617585537135579013728788567606881403181292 : Int) * (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) = (-289081262180362981178275629020127918365277044909091533979603108736009076800111485173066489769345358632064022550852339356169203223283796 : Int) * 931187690513 * 1698538919181654373864974979408812894738669116761382098724929769482857609596459904201741364522117775371688734554626563231785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0) = N3.frac (-289081262180362981178275629020127918365277044909091533979603108736009076800111485173066489769345358632064022550852339356169203223283796) (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-289081262180362981178275629020127918365277044909091533979603108736009076800111485173066489769345358632064022550852339356169203223283796 : Int) * (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) = (-578162524360725962356551258040255836730554089818183067959206217472018153600222970346132979538690717264128045101704678712338406446567592 : Int) * 1 * 1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) = N3.frac (-578162524360725962356551258040255836730554089818183067959206217472018153600222970346132979538690717264128045101704678712338406446567592) (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (395807430127362375000142748697128952483955467930201457621563826860836385320390067038830966128098410386857132733750461978258096616317569525484095227279788753 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168323937263 : Int) * (517309643001807845564553554467773511869349274680491021268135081520712594379894550707036132289114915091058297347902548297867388514636481 : Int) * (395807430127362375000142748697128952483955467930201457621563826860836385320390067038830966128098410386857132733750461978258096616317569525484095227279788753 : Int) = (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 931187690513 * 425056553216793880941367994001517751551437349203267600627632381758462650508512121039706021065129438706868784613257479243155598163651355472204481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) = N3.frac (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503) (395807430127362375000142748697128952483955467930201457621563826860836385320390067038830966128098410386857132733750461978258096616317569525484095227279788753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (931187690513 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-168323937263 : Int) * (-168323937263 : Int) * (867110514962934670203169 : Int) = (28332947855718359931169 : Int) * 931187690513 * 931187690513 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) = N3.frac (28332947855718359931169) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082P01LogY ^ 2) = (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogY) := pow_two q11EdgeS005G013082P01LogY
  have hBridge39 : (q11EdgeS005G013082P01LogY ^ 2) = N3.frac (28332947855718359931169) (867110514962934670203169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 867110514962934670203169 - (28332947855718359931169 : Int) * 1) * (867110514962934670203169 : Int) = (838777567107216310272000 : Int) * 1 * 867110514962934670203169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2)) = N3.frac (838777567107216310272000) (867110514962934670203169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (395807430127362375000142748697128952483955467930201457621563826860836385320390067038830966128098410386857132733750461978258096616317569525484095227279788753 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (867110514962934670203169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (382874371324374829095864315768785558418663229684798202042188117370058011422413707288849607807364925882590119064635898883774324080593992679360795261272064000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (838777567107216310272000 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 867110514962934670203169 * (382874371324374829095864315768785558418663229684798202042188117370058011422413707288849607807364925882590119064635898883774324080593992679360795261272064000 : Int) = (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 395807430127362375000142748697128952483955467930201457621563826860836385320390067038830966128098410386857132733750461978258096616317569525484095227279788753 * (838777567107216310272000 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))) = N3.frac (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503) (382874371324374829095864315768785558418663229684798202042188117370058011422413707288849607807364925882590119064635898883774324080593992679360795261272064000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (382874371324374829095864315768785558418663229684798202042188117370058011422413707288849607807364925882590119064635898883774324080593992679360795261272064000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * (191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 : Int) = (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 1 * 382874371324374829095864315768785558418663229684798202042188117370058011422413707288849607807364925882590119064635898883774324080593992679360795261272064000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2)))) = N3.frac (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503) (191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G013082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G013082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((762863753251 : Int) * 549755813888 - (381431876625 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (762863753250 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (381431876625 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (762863753250 : Int) = (1 : Int) * 1099511627776 * (381431876625 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) / q11EdgeS005G013082P01LogDown) = N3.frac (1) (762863753250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-578162524360725962356551258040255836730554089818183067959206217472018153600222970346132979538690717264128045101704678712338406446567592 : Int) * 191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 - (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705) * (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) = (-5388330624214336502281554815024858562487343676770895469844904963438798938631647932700512354370884621943831576762380422591180427682651872048810357600009879331 : Int) * 1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 * 191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) = N3.frac (-5388330624214336502281554815024858562487343676770895469844904963438798938631647932700512354370884621943831576762380422591180427682651872048810357600009879331) (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5388330624214336502281554815024858562487343676770895469844904963438798938631647932700512354370884621943831576762380422591180427682651872048810357600009879331 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000) * (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Int) = (18421625438627300159292387949896165605199254324618289866228582229919806898799485565047508857974648287407051070130449865896978544903916528121874183217247462914162404974677 : Int) * 14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogK : Rat) * L2.lo)) = N3.frac (18421625438627300159292387949896165605199254324618289866228582229919806898799485565047508857974648287407051070130449865896978544903916528121874183217247462914162404974677) (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-578162524360725962356551258040255836730554089818183067959206217472018153600222970346132979538690717264128045101704678712338406446567592 : Int) * 191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 + (87075595894181230792389105318837161967189533163953525033972368162901817371455336741766722224107147545584868775063947824328057741031317785095091503 : Int) * 1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705) * (4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000 : Int) = (-1796110203601564911525881757665645447795473577941235787532020702735684747181589352498796832046269799810443618247436877077110820912043659976662472898455262623 : Int) * 1581658533399211892317911116776222209530635463512308934617608314102863643823755284094224766062292125156148142894622209054968235664555705 * 191437185662187414547932157884392779209331614842399101021094058685029005711206853644424803903682462941295059532317949441887162040296996339680397630636032000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) = N3.frac (-1796110203601564911525881757665645447795473577941235787532020702735684747181589352498796832046269799810443618247436877077110820912043659976662472898455262623) (4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (762863753250 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1796110203601564911525881757665645447795473577941235787532020702735684747181589352498796832046269799810443618247436877077110820912043659976662472898455262623 : Int) * 762863753250 + (1 : Int) * 4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000) * (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) = (-5388330610785371935148272291550736302478790621566675003269105540974680965171976605250572408791348039494731259005154378311685068141524434469370636247450484957 : Int) * 4913554431996143640063592052366081333039511447621576926208080839582411146587642576873569966861183215493239861329494035675103825700956239385130205852991488000 * 762863753250 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) / q11EdgeS005G013082P01LogDown)) = N3.frac (-5388330610785371935148272291550736302478790621566675003269105540974680965171976605250572408791348039494731259005154378311685068141524434469370636247450484957) (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5388330610785371935148272291550736302478790621566675003269105540974680965171976605250572408791348039494731259005154378311685068141524434469370636247450484957 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000) * (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Int) = (18421625489854734573766963705092205533363712909828398472852872531460115676563979774217610706650564997992534726662011122023287287904389244210989451274735954324056930951083 : Int) * 14740663295988430920190776157098243999118534342864730778624242518747233439762927730620709900583549646479719583988482107025311477102868718155390617558974464000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) / q11EdgeS005G013082P01LogDown)) + ((q11EdgeS005G013082P01LogK : Rat) * L2.hi)) = N3.frac (18421625489854734573766963705092205533363712909828398472852872531460115676563979774217610706650564997992534726662011122023287287904389244210989451274735954324056930951083) (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (360205773843 : Int) * 56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 ≤ (18421625438627300159292387949896165605199254324618289866228582229919806898799485565047508857974648287407051070130449865896978544903916528121874183217247462914162404974677 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (18421625438627300159292387949896165605199254324618289866228582229919806898799485565047508857974648287407051070130449865896978544903916528121874183217247462914162404974677 : Int) * 1099511627776 < ((360205773843 : Int)+1) * 56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogK : Rat) * L2.lo))) = N3.frac (360205773843) 1099511627776 := root129_rdn_cert (360205773843 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((360205774846 : Int)-1) * 56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 < (18421625489854734573766963705092205533363712909828398472852872531460115676563979774217610706650564997992534726662011122023287287904389244210989451274735954324056930951083 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (18421625489854734573766963705092205533363712909828398472852872531460115676563979774217610706650564997992534726662011122023287287904389244210989451274735954324056930951083 : Int) * 1099511627776 ≤ (360205774846 : Int) * 56231167968705867462885956409829116817926537867983744730469675135601934203197203562243308641752432428282621704057625225163694294368243095990717382656000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) / q11EdgeS005G013082P01LogDown)) + ((q11EdgeS005G013082P01LogK : Rat) * L2.hi))) = N3.frac (360205774846) 1099511627776 := root129_rup_cert (360205774846 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082P01LogPositive.lo = N3.frac (360205773843) (1099511627776) := by simp only [q11EdgeS005G013082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082P01LogPositive.hi = N3.frac (180102887423) (549755813888) := by simp only [q11EdgeS005G013082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (360205773843 : Int) * 1099511627776 = (360205773843 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogK : Rat) * L2.lo))) = q11EdgeS005G013082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (360205774846 : Int) * 549755813888 = (180102887423 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082P01LogY * q11EdgeS005G013082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P01LogY) * q11EdgeS005G013082P01LogP6) / ((1 : Rat) - (q11EdgeS005G013082P01LogY ^ 2))))) + ((q11EdgeS005G013082P01LogUp - q11EdgeS005G013082P01LogDown) / q11EdgeS005G013082P01LogDown)) + ((q11EdgeS005G013082P01LogK : Rat) * L2.hi))) = q11EdgeS005G013082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082P01LogValue : QI := ⟨((360205773843 : Rat) / 1099511627776), ((180102887423 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P01LogValue_exact : logI q11EdgeS005G013082P01LogArgument = q11EdgeS005G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P01LogArgument q11EdgeS005G013082P01LogK q11EdgeS005G013082P01LogPositive q11EdgeS005G013082P01LogValue q11EdgeS005G013082P01LogK_exact q11EdgeS005G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01LogArgument = N3.frac (15751029724947882427248031712889298633409) (11350939311398733454524579121236006250000) := by simp only [q11EdgeS005G013082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (11350939311398733454524579121236006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 11350939311398733454524579121236006250000 < (15751029724947882427248031712889298633409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P01LogPositive.lo = N3.frac (360205773843) (1099511627776) := by simp only [q11EdgeS005G013082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P01LogPositive.hi = N3.frac (180102887423) (549755813888) := by simp only [q11EdgeS005G013082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P01LogValue.lo = N3.frac (360205773843) (1099511627776) := by simp only [q11EdgeS005G013082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P01LogValue.hi = N3.frac (180102887423) (549755813888) := by simp only [q11EdgeS005G013082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (360205773843 : Int) * 1099511627776 = (360205773843 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P01LogPositive.lo = q11EdgeS005G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (180102887423 : Int) * 549755813888 = (180102887423 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P01LogPositive.hi = q11EdgeS005G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P01AtanMagnitude : Rat := ((43911966126143903903 : Rat) / 117570272415625000000)
def q11EdgeS005G013082P01AtanReduced : Rat := ((43911966126143903903 : Rat) / 117570272415625000000)
def q11EdgeS005G013082P01AtanRatio : Rat := ((58077592088950615612 : Rat) / 514193055788643903903)
def q11EdgeS005G013082P01AtanDown : Rat := ((62094370097 : Rat) / 549755813888)
def q11EdgeS005G013082P01AtanUp : Rat := ((124188740195 : Rat) / 1099511627776)
def q11EdgeS005G013082P01AtanIndex : Nat := 1
theorem q11EdgeS005G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P01AtanArgument = q11EdgeS005G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P01AtanArgument = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 117570272415625000000 ≤ (43911966126143903903 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P01AtanMagnitude = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43911966126143903903 : Int) * 117570272415625000000 = (43911966126143903903 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P01AtanArgument = q11EdgeS005G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P01AtanMagnitude = q11EdgeS005G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P01AtanMagnitude = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (43911966126143903903 : Int) * 1 ≤ (1 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P01AtanReduced = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43911966126143903903 : Int) * 117570272415625000000 = (43911966126143903903 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P01AtanMagnitude = q11EdgeS005G013082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P01AtanIndex_exact : atIdx q11EdgeS005G013082P01AtanReduced = q11EdgeS005G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P01AtanReduced = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 117570272415625000000 ≤ (43911966126143903903 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (43911966126143903903 : Int) * 8 < (3 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082P01AtanIndex]
theorem q11EdgeS005G013082P01AtanRatio_exact : (q11EdgeS005G013082P01AtanReduced - (q11EdgeS005G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P01AtanReduced * ((q11EdgeS005G013082P01AtanIndex : Rat) / 4)) = q11EdgeS005G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P01AtanReduced = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((43911966126143903903 : Int) * 4 - (1 : Int) * 117570272415625000000) * (117570272415625000000 : Int) = (14519398022237653903 : Int) * 117570272415625000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P01AtanReduced - ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14519398022237653903) (117570272415625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43911966126143903903 : Int) * (1 : Int) * (470281089662500000000 : Int) = (43911966126143903903 : Int) * 117570272415625000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P01AtanReduced * ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (43911966126143903903) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 470281089662500000000 + (43911966126143903903 : Int) * 1) * (470281089662500000000 : Int) = (514193055788643903903 : Int) * 1 * 470281089662500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P01AtanReduced * ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (514193055788643903903) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117570272415625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (514193055788643903903 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (514193055788643903903 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (14519398022237653903 : Int) * 470281089662500000000 * (514193055788643903903 : Int) = (58077592088950615612 : Int) * 117570272415625000000 * (514193055788643903903 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P01AtanReduced - ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P01AtanReduced * ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (58077592088950615612) (514193055788643903903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P01AtanRatio = N3.frac (58077592088950615612) (514193055788643903903) := by simp only [q11EdgeS005G013082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (514193055788643903903 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (514193055788643903903 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (58077592088950615612 : Int) * 514193055788643903903 = (58077592088950615612 : Int) * 514193055788643903903 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P01AtanReduced - ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P01AtanReduced * ((q11EdgeS005G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P01AtanDown_exact : rdn q11EdgeS005G013082P01AtanRatio = q11EdgeS005G013082P01AtanDown := by
  have hBridge1 : q11EdgeS005G013082P01AtanRatio = N3.frac (58077592088950615612) (514193055788643903903) := by simp only [q11EdgeS005G013082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (514193055788643903903 : Nat) := by decide +kernel
  have hInt3 : (124188740194 : Int) * 514193055788643903903 ≤ (58077592088950615612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (58077592088950615612 : Int) * 1099511627776 < ((124188740194 : Int)+1) * 514193055788643903903 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P01AtanRatio) = N3.frac (124188740194) 1099511627776 := root129_rdn_cert (124188740194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124188740194 : Int) * 549755813888 = (62094370097 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P01AtanRatio) = q11EdgeS005G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P01AtanUp_exact : rup q11EdgeS005G013082P01AtanRatio = q11EdgeS005G013082P01AtanUp := by
  have hBridge1 : q11EdgeS005G013082P01AtanRatio = N3.frac (58077592088950615612) (514193055788643903903) := by simp only [q11EdgeS005G013082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (514193055788643903903 : Nat) := by decide +kernel
  have hInt3 : ((124188740195 : Int)-1) * 514193055788643903903 < (58077592088950615612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (58077592088950615612 : Int) * 1099511627776 ≤ (124188740195 : Int) * 514193055788643903903 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P01AtanRatio) = N3.frac (124188740195) 1099511627776 := root129_rup_cert (124188740195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P01AtanUp = N3.frac (124188740195) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124188740195 : Int) * 1099511627776 = (124188740195 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P01AtanRatio) = q11EdgeS005G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P01AtanH0 : Rat := ((8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G013082P01AtanH1 : Rat := ((9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G013082P01AtanH2 : Rat := ((18959015909100308111980176343752550609799165595934603209215107891037025637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G013082P01AtanH3 : Rat := ((8954248555372674669805149295372106942408465442175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G013082P01AtanH4 : Rat := ((3289844606760541360337303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P01AtanP1 : Rat := ((3855710797743207789409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G013082P01AtanP2 : Rat := ((14866505755833563805629924916184212492569281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G013082P01AtanP3 : Rat := ((57320946767479020579384948547739357994237577196254894170790544929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G013082P01AtanP4 : Rat := ((221012993388232482252808788951397218567242663337923165326798054158629379407640584856961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G013082P01AtanP5 : Rat := ((852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G013082P01AtanP6 : Rat := ((3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G013082P01AtanH6_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 6 0 = q11EdgeS005G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P01AtanH5_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 5 1 = q11EdgeS005G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3855710797743207789409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH6)) = q11EdgeS005G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 5 0 q11EdgeS005G013082P01AtanH6 q11EdgeS005G013082P01AtanH5 q11EdgeS005G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75e6b76e132f7d89 : q11EdgeS005G013082P01AtanH4 = N3.frac (3289844606760541360337303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanH4_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 4 2 = q11EdgeS005G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH4 = N3.frac (3289844606760541360337303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75e6b76e132f7d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3855710797743207789409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3855710797743207789409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH5) = N3.frac (-3855710797743207789409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3855710797743207789409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3289844606760541360337303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH5)) = N3.frac (3289844606760541360337303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3289844606760541360337303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3289844606760541360337303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH5)) = q11EdgeS005G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 4 1 q11EdgeS005G013082P01AtanH5 q11EdgeS005G013082P01AtanH4 q11EdgeS005G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b26b139389513ad : q11EdgeS005G013082P01AtanH3 = N3.frac (8954248555372674669805149295372106942408465442175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanH3_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 3 3 = q11EdgeS005G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH3 = N3.frac (8954248555372674669805149295372106942408465442175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b26b139389513ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH4 = N3.frac (3289844606760541360337303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75e6b76e132f7d89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3855710797743207789409 : Int) * (3289844606760541360337303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12684689373183876654307229579984891673231023927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH4) = N3.frac (-12684689373183876654307229579984891673231023927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12684689373183876654307229579984891673231023927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8954248555372674669805149295372106942408465442175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH4)) = N3.frac (8954248555372674669805149295372106942408465442175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8954248555372674669805149295372106942408465442175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8954248555372674669805149295372106942408465442175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH4)) = q11EdgeS005G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 3 2 q11EdgeS005G013082P01AtanH4 q11EdgeS005G013082P01AtanH3 q11EdgeS005G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e960e14441dc350 : q11EdgeS005G013082P01AtanH2 = N3.frac (18959015909100308111980176343752550609799165595934603209215107891037025637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanH2_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 2 4 = q11EdgeS005G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH2 = N3.frac (18959015909100308111980176343752550609799165595934603209215107891037025637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e960e14441dc350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH3 = N3.frac (8954248555372674669805149295372106942408465442175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b26b139389513ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3855710797743207789409 : Int) * (8954248555372674669805149295372106942408465442175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-34524992840626941357793381295872788879061694984341664339081851466924575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH3) = N3.frac (-34524992840626941357793381295872788879061694984341664339081851466924575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-34524992840626941357793381295872788879061694984341664339081851466924575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18959015909100308111980176343752550609799165595934603209215107891037025637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH3)) = N3.frac (18959015909100308111980176343752550609799165595934603209215107891037025637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18959015909100308111980176343752550609799165595934603209215107891037025637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18959015909100308111980176343752550609799165595934603209215107891037025637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH3)) = q11EdgeS005G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 2 3 q11EdgeS005G013082P01AtanH3 q11EdgeS005G013082P01AtanH2 q11EdgeS005G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69077bb9a174a6da : q11EdgeS005G013082P01AtanH1 = N3.frac (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanH1_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 1 5 = q11EdgeS005G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH1 = N3.frac (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69077bb9a174a6da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH2 = N3.frac (18959015909100308111980176343752550609799165595934603209215107891037025637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e960e14441dc350
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3855710797743207789409 : Int) * (18959015909100308111980176343752550609799165595934603209215107891037025637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-73100482355303316846561153456516270172561906016250221695688823959441676749009762557245230078533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH2) = N3.frac (-73100482355303316846561153456516270172561906016250221695688823959441676749009762557245230078533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-73100482355303316846561153456516270172561906016250221695688823959441676749009762557245230078533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH2)) = N3.frac (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH2)) = q11EdgeS005G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 1 4 q11EdgeS005G013082P01AtanH2 q11EdgeS005G013082P01AtanH1 q11EdgeS005G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32aad56838520deb : q11EdgeS005G013082P01AtanH0 = N3.frac (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanH0_exact : hsum (-q11EdgeS005G013082P01AtanDown ^ 2) 0 6 = q11EdgeS005G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge8 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (-3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P01AtanH0 = N3.frac (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32aad56838520deb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P01AtanH1 = N3.frac (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69077bb9a174a6da
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3855710797743207789409 : Int) * (9563872277365990218959103184925642684382608888210054267713815305082213726675364593991665748092347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-36875525608076971581288204347425799099383806600798283683750915813024851391743273165771660407814397184979894472660552923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH1) = N3.frac (-36875525608076971581288204347425799099383806600798283683750915813024851391743273165771660407814397184979894472660552923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-36875525608076971581288204347425799099383806600798283683750915813024851391743273165771660407814397184979894472660552923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH1)) = N3.frac (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P01AtanDown ^ 2)) * q11EdgeS005G013082P01AtanH1)) = q11EdgeS005G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P01AtanDown ^ 2) 0 5 q11EdgeS005G013082P01AtanH1 q11EdgeS005G013082P01AtanH0 q11EdgeS005G013082P01AtanH1_exact hBridge33
theorem q11EdgeS005G013082P01AtanP0_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8965d9b027676d0 : q11EdgeS005G013082P01AtanP1 = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP1_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP1 = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8965d9b027676d0
  have hBridge2 : q11EdgeS005G013082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP0 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3855710797743207789409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3855710797743207789409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP0 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 0 q11EdgeS005G013082P01AtanP0 q11EdgeS005G013082P01AtanP1 q11EdgeS005G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3646a3095e5c3d1a : q11EdgeS005G013082P01AtanP2 = N3.frac (14866505755833563805629924916184212492569281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP2_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP2 = N3.frac (14866505755833563805629924916184212492569281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3646a3095e5c3d1a
  have hBridge2 : q11EdgeS005G013082P01AtanP1 = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8965d9b027676d0
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3855710797743207789409 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14866505755833563805629924916184212492569281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP1 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (14866505755833563805629924916184212492569281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14866505755833563805629924916184212492569281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14866505755833563805629924916184212492569281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP1 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 1 q11EdgeS005G013082P01AtanP1 q11EdgeS005G013082P01AtanP2 q11EdgeS005G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c98d051b1a019bb : q11EdgeS005G013082P01AtanP3 = N3.frac (57320946767479020579384948547739357994237577196254894170790544929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP3_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP3 = N3.frac (57320946767479020579384948547739357994237577196254894170790544929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c98d051b1a019bb
  have hBridge2 : q11EdgeS005G013082P01AtanP2 = N3.frac (14866505755833563805629924916184212492569281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3646a3095e5c3d1a
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14866505755833563805629924916184212492569281 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57320946767479020579384948547739357994237577196254894170790544929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP2 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (57320946767479020579384948547739357994237577196254894170790544929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57320946767479020579384948547739357994237577196254894170790544929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57320946767479020579384948547739357994237577196254894170790544929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP2 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 2 q11EdgeS005G013082P01AtanP2 q11EdgeS005G013082P01AtanP3 q11EdgeS005G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_521f4d0d91038403 : q11EdgeS005G013082P01AtanP4 = N3.frac (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP4_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP4 = N3.frac (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_521f4d0d91038403
  have hBridge2 : q11EdgeS005G013082P01AtanP3 = N3.frac (57320946767479020579384948547739357994237577196254894170790544929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c98d051b1a019bb
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57320946767479020579384948547739357994237577196254894170790544929 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP3 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP3 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 3 q11EdgeS005G013082P01AtanP3 q11EdgeS005G013082P01AtanP4 q11EdgeS005G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e53354eab5fd818c : q11EdgeS005G013082P01AtanP5 = N3.frac (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP5_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP5 = N3.frac (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e53354eab5fd818c
  have hBridge2 : q11EdgeS005G013082P01AtanP4 = N3.frac (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_521f4d0d91038403
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221012993388232482252808788951397218567242663337923165326798054158629379407640584856961 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP4 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP4 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 4 q11EdgeS005G013082P01AtanP4 q11EdgeS005G013082P01AtanP5 q11EdgeS005G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70ebc7f3bef81d9e : q11EdgeS005G013082P01AtanP6 = N3.frac (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanP6_exact : (q11EdgeS005G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P01AtanP6 = N3.frac (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70ebc7f3bef81d9e
  have hBridge2 : q11EdgeS005G013082P01AtanP5 = N3.frac (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e53354eab5fd818c
  have hBridge3 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62094370097 : Int) * (62094370097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3855710797743207789409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P01AtanDown ^ 2) = (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanDown) := pow_two q11EdgeS005G013082P01AtanDown
  have hBridge10 : (q11EdgeS005G013082P01AtanDown ^ 2) = N3.frac (3855710797743207789409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (852162185048556172814999927185275408183220757504298038146802775717639667802846867819253333263850865275726049 : Int) * (3855710797743207789409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P01AtanP5 * (q11EdgeS005G013082P01AtanDown ^ 2)) = N3.frac (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P01AtanP5 * (q11EdgeS005G013082P01AtanDown ^ 2)) = q11EdgeS005G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P01AtanDown ^ 2) 5 q11EdgeS005G013082P01AtanP5 q11EdgeS005G013082P01AtanP6 q11EdgeS005G013082P01AtanP5_exact hBridge19
def q11EdgeS005G013082P01AtanSeries : QI := ⟨((2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903 : Rat) / (45045 * 2 ^ 507)), ((2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082P01AtanShifted : QI := ⟨((643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G013082P01AtanPositive : QI := ⟨((643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G013082P01AtanValue : QI := ⟨((393021523147 : Rat) / 1099511627776), ((393021523149 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a68cb74785e833da : q11EdgeS005G013082P01AtanSeries.lo = N3.frac (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54b0777a03135490 : q11EdgeS005G013082P01AtanSeries.hi = N3.frac (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanSeries_exact : atser q11EdgeS005G013082P01AtanRatio = q11EdgeS005G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P01AtanRatio q11EdgeS005G013082P01AtanDown q11EdgeS005G013082P01AtanUp q11EdgeS005G013082P01AtanH0 q11EdgeS005G013082P01AtanP6 q11EdgeS005G013082P01AtanSeries
    q11EdgeS005G013082P01AtanDown_exact q11EdgeS005G013082P01AtanUp_exact q11EdgeS005G013082P01AtanH0_exact q11EdgeS005G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01AtanDown = N3.frac (62094370097) (549755813888) := by simp only [q11EdgeS005G013082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P01AtanUp = N3.frac (124188740195) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P01AtanH0 = N3.frac (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32aad56838520deb
  have hBridge7 : q11EdgeS005G013082P01AtanP6 = N3.frac (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70ebc7f3bef81d9e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (62094370097 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62094370097 : Int) * (8700913368504362738533711728260421998315099174017619169400462629512506408655478152021456024275464495320297928657778963237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (540277734885844843245648739165712137560778078534709051103554064119967367629137584538117919056170908649001904138378629401259235123989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) = N3.frac (540277734885844843245648739165712137560778078534709051103554064119967367629137584538117919056170908649001904138378629401259235123989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62094370097 : Int) * (3285690938320163578551673727327477687350490928634542367619157126111453536465142136663289854212555921425390677655675289144767615041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) = N3.frac (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat)) = N3.frac (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((540277734885844843245648739165712137560778078534709051103554064119967367629137584538117919056170908649001904138378629401259235123989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) - ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat))) = N3.frac (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((540277734885844843245648739165712137560778078534709051103554064119967367629137584538117919056170908649001904138378629401259235123989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (204022909148411436724167559663463862235851039077274488633170571335959498363886020973679672881059621889297060511165129736612686899415877828977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2122756036266524186911414088743165017037730498954044821228602814220037390304880556563673231696384914738926726270077396944097612519836932199703787920190587513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) + ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat))) = N3.frac (2122756036266524186911414088743165017037730498954044821228602814220037390304880556563673231696384914738926726270077396944097612519836932199703787920190587513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((124188740195 : Int) * 549755813888 - (62094370097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082P01AtanUp - q11EdgeS005G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2122756036266524186911414088743165017037730498954044821228602814220037390304880556563673231696384914738926726270077396944097612519836932199703787920190587513 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) + ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P01AtanUp - q11EdgeS005G013082P01AtanDown)) = N3.frac (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082P01AtanSeries.lo = N3.frac (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a68cb74785e833da
  have hBridge52 : q11EdgeS005G013082P01AtanSeries.hi = N3.frac (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54b0777a03135490
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) - ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat))) = q11EdgeS005G013082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanH0) + ((q11EdgeS005G013082P01AtanDown * q11EdgeS005G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P01AtanUp - q11EdgeS005G013082P01AtanDown)) = q11EdgeS005G013082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48d7ecbad7ebe3e6 : q11EdgeS005G013082P01AtanShifted.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e37817c92797cf81 : q11EdgeS005G013082P01AtanShifted.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanShifted_exact : atanS q11EdgeS005G013082P01AtanReduced = q11EdgeS005G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P01AtanReduced q11EdgeS005G013082P01AtanRatio q11EdgeS005G013082P01AtanIndex q11EdgeS005G013082P01AtanSeries q11EdgeS005G013082P01AtanShifted
    q11EdgeS005G013082P01AtanIndex_exact q11EdgeS005G013082P01AtanRatio_exact q11EdgeS005G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P01AtanSeries.lo = N3.frac (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a68cb74785e833da
  have hBridge9 : q11EdgeS005G013082P01AtanSeries.hi = N3.frac (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54b0777a03135490
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2122756036265110308151015597486666535849262694388750373527797302013809518245522357240011501571037314605860983090384568314755238170762206279490835886835776903 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082P01AtanSeries.lo) = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2122756036283689612137120127569164046238906423788327731792121323191039676101551072918059992238171925043186369317061577133595141978861035479058468195046769273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082P01AtanSeries.hi) = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P01AtanShifted.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48d7ecbad7ebe3e6
  have hBridge21 : q11EdgeS005G013082P01AtanShifted.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e37817c92797cf81
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082P01AtanSeries.lo) = q11EdgeS005G013082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082P01AtanSeries.hi) = q11EdgeS005G013082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b6192093fa18ab3d : q11EdgeS005G013082P01AtanPositive.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6dcb0f501a448abd : q11EdgeS005G013082P01AtanPositive.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P01AtanPositive_exact : atanP q11EdgeS005G013082P01AtanMagnitude = q11EdgeS005G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P01AtanMagnitude q11EdgeS005G013082P01AtanReduced q11EdgeS005G013082P01AtanShifted q11EdgeS005G013082P01AtanPositive
    q11EdgeS005G013082P01AtanReduced_exact q11EdgeS005G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01AtanMagnitude = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (43911966126143903903 : Int) * 1 ≤ (1 : Int) * 117570272415625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P01AtanShifted.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48d7ecbad7ebe3e6
  have hBridge10 : q11EdgeS005G013082P01AtanShifted.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e37817c92797cf81
  have hBridge11 : q11EdgeS005G013082P01AtanPositive.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6192093fa18ab3d
  have hBridge12 : q11EdgeS005G013082P01AtanPositive.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dcb0f501a448abd
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P01AtanShifted.lo = q11EdgeS005G013082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P01AtanShifted.hi = q11EdgeS005G013082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P01AtanValue_exact : atanI q11EdgeS005G013082P01AtanArgument = q11EdgeS005G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P01AtanArgument q11EdgeS005G013082P01AtanMagnitude q11EdgeS005G013082P01AtanPositive q11EdgeS005G013082P01AtanValue
    q11EdgeS005G013082P01AtanMagnitude_exact q11EdgeS005G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01AtanArgument = N3.frac (43911966126143903903) (117570272415625000000) := by simp only [q11EdgeS005G013082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (117570272415625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 117570272415625000000 ≤ (43911966126143903903 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P01AtanPositive.lo = N3.frac (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6192093fa18ab3d
  have hBridge10 : q11EdgeS005G013082P01AtanPositive.hi = N3.frac (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dcb0f501a448abd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (393021523147 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19570466063215154651638823231728244927686180376728587447129081911515729502135340469580633922464862906408816502943099233855945188322306126313931965641493812997453326057472 rfl
  have hInt13 : (643385082976637866628504185186539347855784510549601774137502196952185059445201773883640018759177091751817396637572781189504758699068542874671055710414152963192385408377047 : Int) * 1099511627776 < ((393021523147 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1780354826083778382149436981133496410975617542328469818830640201241442606179609841716904977757471083857039556135313045768709866836939016262445632551734506187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS005G013082P01AtanPositive.lo) = N3.frac (393021523147) 1099511627776 := root129_rdn_cert (393021523147 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((393021523149 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167826403527653567116520391325014344044658635249054591778315258889896214346291319771916085544036282319386385277663649816248393043255592611943944607656176748975408518529023 rfl
  have hInt17 : (643385082978409727134929251118361555143242761229794602739348250386940068174874308802909239060142500378416986267865198632313720245379870876610051194424372603705072994443049 : Int) * 1099511627776 ≤ (393021523149 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1632098888619339969684555413040210311858645087456143814499454024263062121335453862414569526135899664444061987360592495186317418982005729776815619909719823251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS005G013082P01AtanPositive.hi) = N3.frac (393021523149) 1099511627776 := root129_rup_cert (393021523149 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082P01AtanValue.lo = N3.frac (393021523147) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082P01AtanValue.hi = N3.frac (393021523149) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (393021523147 : Int) * 1099511627776 = (393021523147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082P01AtanPositive.lo) = q11EdgeS005G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (393021523149 : Int) * 1099511627776 = (393021523149 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082P01AtanPositive.hi) = q11EdgeS005G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082P01 : EV := ⟨⟨((54764022465 : Rat) / 1099511627776), ((54764022675 : Rat) / 1099511627776)⟩, ⟨((360205773843 : Rat) / 2199023255552), ((180102887423 : Rat) / 1099511627776)⟩, ⟨((393021523147 : Rat) / 1099511627776), ((393021523149 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P01AtU_exact : edge q11EdgeS005G013082P01U q11EdgeS005G013082Y = q11EdgeS005G013082P01 := by
  refine q11Edge082_exact q11EdgeS005G013082P01U q11EdgeS005G013082Y q11EdgeS005G013082P01LogArgument q11EdgeS005G013082P01AtanArgument q11EdgeS005G013082P01LogValue q11EdgeS005G013082P01AtanValue q11EdgeS005G013082P01
    q11EdgeS005G013082P01LogArgument_exact q11EdgeS005G013082P01AtanArgument_exact q11EdgeS005G013082P01LogValue_exact q11EdgeS005G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P01U = N3.frac (43911966126143903903) (106540787078933922500) := by simp only [q11EdgeS005G013082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (106540787078933922500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 106540787078933922500 ≤ (43911966126143903903 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P01LogValue.lo = N3.frac (360205773843) (1099511627776) := by simp only [q11EdgeS005G013082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P01LogValue.hi = N3.frac (180102887423) (549755813888) := by simp only [q11EdgeS005G013082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (360205773843 : Int) * (2199023255552 : Int) = (360205773843 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) = N3.frac (360205773843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (180102887423 : Int) * (1099511627776 : Int) = (180102887423 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) = N3.frac (180102887423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P01AtanValue.lo = N3.frac (393021523147) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P01AtanValue.hi = N3.frac (393021523149) (1099511627776) := by simp only [q11EdgeS005G013082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((360205773843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1838817481709 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1838817481709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (43911966126143903903 : Int) * (-1838817481709 : Int) * (234285668451389730653439262720000 : Int) = (-80746090968966845601856556210227 : Int) * 106540787078933922500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-80746090968966845601856556210227) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (393021523147 : Int) * (2928570855642371633167990784 : Int) = (1155191188539916413549296875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.lo) = N3.frac (1155191188539916413549296875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-80746090968966845601856556210227 : Int) * 2928570855642371633167990784 + (1155191188539916413549296875 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (11669204114226467482087193789773 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.lo)) = N3.frac (11669204114226467482087193789773) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((180102887423 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-919408740353 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-919408740353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (106540787078933922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (43911966126143903903 : Int) * (-919408740353 : Int) * (117142834225694865326719631360000 : Int) = (-40373045462461571788667110297759 : Int) * 106540787078933922500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-40373045462461571788667110297759) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (393021523149 : Int) * (2928570855642371633167990784 : Int) = (1155191188545794927170078125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.hi) = N3.frac (1155191188545794927170078125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-40373045462461571788667110297759 : Int) * 2928570855642371633167990784 + (1155191188545794927170078125 : Int) * 117142834225694865326719631360000) * (117142834225694865326719631360000 : Int) = (5834602079370225298136014702241 : Int) * 117142834225694865326719631360000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.hi)) = N3.frac (5834602079370225298136014702241) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (54764022465 : Int) * 234285668451389730653439262720000 ≤ (11669204114226467482087193789773 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11669204114226467482087193789773 : Int) * 1099511627776 < ((54764022465 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.lo))) = N3.frac (54764022465) 1099511627776 := root129_rdn_cert (54764022465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117142834225694865326719631360000 : Nat) := by decide +kernel
  have hInt83 : ((54764022675 : Int)-1) * 117142834225694865326719631360000 < (5834602079370225298136014702241 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5834602079370225298136014702241 : Int) * 1099511627776 ≤ (54764022675 : Int) * 117142834225694865326719631360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.hi))) = N3.frac (54764022675) 1099511627776 := root129_rup_cert (54764022675 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P01.g.lo = N3.frac (54764022465) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (54764022465 : Int) * 1099511627776 = (54764022465 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.lo))) = q11EdgeS005G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P01.g.hi = N3.frac (54764022675) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (54764022675 : Int) * 1099511627776 = (54764022675 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P01AtanValue.hi))) = q11EdgeS005G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P01.l.lo = N3.frac (360205773843) (2199023255552) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (360205773843 : Int) * 2199023255552 = (360205773843 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.lo) = q11EdgeS005G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P01.l.hi = N3.frac (180102887423) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (180102887423 : Int) * 1099511627776 = (180102887423 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P01LogValue.hi) = q11EdgeS005G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P01.a.lo = N3.frac (393021523147) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (393021523147 : Int) * 1099511627776 = (393021523147 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P01AtanValue.lo = q11EdgeS005G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P01.a.hi = N3.frac (393021523149) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (393021523149 : Int) * 1099511627776 = (393021523149 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P01AtanValue.hi = q11EdgeS005G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P01_exact : edge (q11EdgeS005G013082X - pinnedEdge 1) q11EdgeS005G013082Y = q11EdgeS005G013082P01 := by
  rw [q11EdgeS005G013082P01U_exact]
  exact q11EdgeS005G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
