/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082F02U : Rat := ((2053141427631101057909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082F02LogArgument : Rat := ((4577968802473673250737682587579858971452281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082F02AtanArgument : Rat := ((2053141427631101057909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082F02U_exact : q11EdgeS005G004082X + frequencyEdge 2 = q11EdgeS005G004082F02U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 2 + (5 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (2053141427631101057909 : Int) * 533749224457869205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X + frequencyEdge 2) = N3.frac (2053141427631101057909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082F02U = N3.frac (2053141427631101057909) (533749224457869205000) := by simp only [q11EdgeS005G004082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2053141427631101057909 : Int) * 533749224457869205000 = (2053141427631101057909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X + frequencyEdge 2) = q11EdgeS005G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082F02LogArgument_exact : q11EdgeS005G004082F02U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082F02LogArgument := by
  have hBridge1 : q11EdgeS005G004082F02U = N3.frac (2053141427631101057909) (533749224457869205000) := by simp only [q11EdgeS005G004082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053141427631101057909 : Int) * (2053141427631101057909 : Int) * (284888234609376841934138048887332025000000 : Int) = (4215389721855075782631276337579858971452281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02U * q11EdgeS005G004082F02U) = N3.frac (4215389721855075782631276337579858971452281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02U ^ 2) = (q11EdgeS005G004082F02U * q11EdgeS005G004082F02U) := pow_two q11EdgeS005G004082F02U
  have hBridge8 : (q11EdgeS005G004082F02U ^ 2) = N3.frac (4215389721855075782631276337579858971452281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4215389721855075782631276337579858971452281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082F02U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082F02LogArgument = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 = (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082F02U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082F02AtanArgument_exact : q11EdgeS005G004082F02U / q11EdgeS005G004082Y = q11EdgeS005G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G004082F02U = N3.frac (2053141427631101057909) (533749224457869205000) := by simp only [q11EdgeS005G004082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2053141427631101057909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (2053141427631101057909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02U / q11EdgeS005G004082Y) = N3.frac (2053141427631101057909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082F02AtanArgument = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2053141427631101057909 : Int) * 602145398237500000000 = (2053141427631101057909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F02U / q11EdgeS005G004082Y) = q11EdgeS005G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082F02LogK : Int := 4
def q11EdgeS005G004082F02LogDown : Rat := ((138034666933 : Rat) / 137438953472)
def q11EdgeS005G004082F02LogUp : Rat := ((1104277335465 : Rat) / 1099511627776)
def q11EdgeS005G004082F02LogY : Rat := ((595713461 : Rat) / 275473620405)
theorem q11EdgeS005G004082F02LogK_exact : logRed q11EdgeS005G004082F02LogArgument = q11EdgeS005G004082F02LogK := by
  have hBridge1 : q11EdgeS005G004082F02LogArgument = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-107976236886324772233212881592619436845879 : Int) * 4577968802473673250737682587579858971452281 + (1735107961028559969048797625514002158457544 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082F02LogArgument.num = (4577968802473673250737682587579858971452281 : Int) ∧ q11EdgeS005G004082F02LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-107976236886324772233212881592619436845879) (1735107961028559969048797625514002158457544) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4577968802473673250737682587579858971452281 := by decide +kernel
  have hInt6 : (4577968802473673250737682587579858971452281 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4577968802473673250737682587579858971452281 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4558211753750029470946208782197312400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4577968802473673250737682587579858971452281 : Int) * 1 * (4558211753750029470946208782197312400000000 : Int) = (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F02LogArgument / pow2z (4 : Int)) = N3.frac (4577968802473673250737682587579858971452281) (4558211753750029470946208782197312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4558211753750029470946208782197312400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4577968802473673250737682587579858971452281 : Int) * 3 ≤ (4 : Int) * 4558211753750029470946208782197312400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4558211753750029470946208782197312400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4558211753750029470946208782197312400000000 ≤ (4577968802473673250737682587579858971452281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 137 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4577968802473673250737682587579858971452281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G004082F02LogDown_exact : rdn (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK) = q11EdgeS005G004082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogArgument = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4558211753750029470946208782197312400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4577968802473673250737682587579858971452281 : Int) * 1 * (4558211753750029470946208782197312400000000 : Int) = (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK) = N3.frac (4577968802473673250737682587579858971452281) (4558211753750029470946208782197312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4558211753750029470946208782197312400000000 : Nat) := by decide +kernel
  have hInt17 : (1104277335464 : Int) * 4558211753750029470946208782197312400000000 ≤ (4577968802473673250737682587579858971452281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4577968802473673250737682587579858971452281 : Int) * 1099511627776 < ((1104277335464 : Int)+1) * 4558211753750029470946208782197312400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK)) = N3.frac (1104277335464) 1099511627776 := root129_rdn_cert (1104277335464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F02LogDown = N3.frac (138034666933) (137438953472) := by simp only [q11EdgeS005G004082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1104277335464 : Int) * 137438953472 = (138034666933 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK)) = q11EdgeS005G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F02LogUp_exact : rup (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK) = q11EdgeS005G004082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogArgument = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4558211753750029470946208782197312400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4577968802473673250737682587579858971452281 : Int) * 1 * (4558211753750029470946208782197312400000000 : Int) = (4577968802473673250737682587579858971452281 : Int) * 284888234609376841934138048887332025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK) = N3.frac (4577968802473673250737682587579858971452281) (4558211753750029470946208782197312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4558211753750029470946208782197312400000000 : Nat) := by decide +kernel
  have hInt17 : ((1104277335465 : Int)-1) * 4558211753750029470946208782197312400000000 < (4577968802473673250737682587579858971452281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4577968802473673250737682587579858971452281 : Int) * 1099511627776 ≤ (1104277335465 : Int) * 4558211753750029470946208782197312400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK)) = N3.frac (1104277335465) 1099511627776 := root129_rup_cert (1104277335465 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F02LogUp = N3.frac (1104277335465) (1099511627776) := by simp only [q11EdgeS005G004082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1104277335465 : Int) * 1099511627776 = (1104277335465 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082F02LogArgument / pow2z q11EdgeS005G004082F02LogK)) = q11EdgeS005G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F02LogY_exact : logCoordinate q11EdgeS005G004082F02LogDown = q11EdgeS005G004082F02LogY := by
  have hBridge1 : q11EdgeS005G004082F02LogDown = N3.frac (138034666933) (137438953472) := by simp only [q11EdgeS005G004082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((138034666933 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (595713461 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082F02LogDown - (1 : Rat)) = N3.frac (595713461) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((138034666933 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (275473620405 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F02LogDown + (1 : Rat)) = N3.frac (275473620405) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (595713461 : Int) * 137438953472 * (275473620405 : Int) = (595713461 : Int) * 137438953472 * (275473620405 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082F02LogDown - (1 : Rat)) / (q11EdgeS005G004082F02LogDown + (1 : Rat))) = N3.frac (595713461) (275473620405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082F02LogDown = ((q11EdgeS005G004082F02LogDown - (1 : Rat)) / (q11EdgeS005G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082F02LogDown = N3.frac (595713461) (275473620405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (595713461 : Int) * 275473620405 = (595713461 : Int) * 275473620405 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082F02LogDown = q11EdgeS005G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082F02LogH0 : Rat := ((27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076 : Rat) / 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875)
def q11EdgeS005G004082F02LogH1 : Rat := ((121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081 : Rat) / 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875)
def q11EdgeS005G004082F02LogH2 : Rat := ((961400252951362816300093982399856968031575172985347123168892377576736 : Rat) / 4806985207878223959845830466736297348825681172802711197877910707671875)
def q11EdgeS005G004082F02LogH3 : Rat := ((63345290452790667868131380566506067598290001287 : Rat) / 443415420361128468086399345828484076418793448125)
def q11EdgeS005G004082F02LogH4 : Rat := ((92749562755574100598996 : Rat) / 834742870929418356004275)
def q11EdgeS005G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F02LogP1 : Rat := ((354874527616598521 : Rat) / 75885715539038032364025)
def q11EdgeS005G004082F02LogP2 : Rat := ((125935930351103946357742870099387441 : Rat) / 5758641822871798286836355140629663330114200625)
def q11EdgeS005G004082F02LogP3 : Rat := ((44691453793304865286787077855590151716192826126574761 : Rat) / 436998655261656723622348224248754304438698288436610108897991882515625)
def q11EdgeS005G004082F02LogP4 : Rat := ((15859858553398104145738903241651882443810906542831568780469203428528481 : Rat) / 33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625)
def q11EdgeS005G004082F02LogP5 : Rat := ((5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601 : Rat) / 2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625)
def q11EdgeS005G004082F02LogP6 : Rat := ((1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121 : Rat) / 190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625)
theorem q11EdgeS005G004082F02LogH6_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 6 0 = q11EdgeS005G004082F02LogH6 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082F02LogH5_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 5 1 = q11EdgeS005G004082F02LogH5 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 75885715539038032364025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH6)) = q11EdgeS005G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 5 0 q11EdgeS005G004082F02LogH6 q11EdgeS005G004082F02LogH5 q11EdgeS005G004082F02LogH6_exact hBridge32
theorem q11EdgeS005G004082F02LogH4_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 4 2 = q11EdgeS005G004082F02LogH4 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH4 = N3.frac (92749562755574100598996) (834742870929418356004275) := by simp only [q11EdgeS005G004082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (1 : Int) * (834742870929418356004275 : Int) = (354874527616598521 : Int) * 75885715539038032364025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH5) = N3.frac (354874527616598521) (834742870929418356004275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 834742870929418356004275 + (354874527616598521 : Int) * 9) * (834742870929418356004275 : Int) = (92749562755574100598996 : Int) * 9 * 834742870929418356004275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH5)) = N3.frac (92749562755574100598996) (834742870929418356004275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92749562755574100598996 : Int) * 834742870929418356004275 = (92749562755574100598996 : Int) * 834742870929418356004275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH5)) = q11EdgeS005G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 4 1 q11EdgeS005G004082F02LogH5 q11EdgeS005G004082F02LogH4 q11EdgeS005G004082F02LogH5_exact hBridge32
theorem q11EdgeS005G004082F02LogH3_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 3 3 = q11EdgeS005G004082F02LogH3 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH3 = N3.frac (63345290452790667868131380566506067598290001287) (443415420361128468086399345828484076418793448125) := by simp only [q11EdgeS005G004082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH4 = N3.frac (92749562755574100598996) (834742870929418356004275) := by simp only [q11EdgeS005G004082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (834742870929418356004275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63345060051589781155199906546926296631256206875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (92749562755574100598996 : Int) * (63345060051589781155199906546926296631256206875 : Int) = (32914457269530418782002797110138147684916 : Int) * 75885715539038032364025 * 834742870929418356004275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH4) = N3.frac (32914457269530418782002797110138147684916) (63345060051589781155199906546926296631256206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63345060051589781155199906546926296631256206875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (443415420361128468086399345828484076418793448125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63345060051589781155199906546926296631256206875 + (32914457269530418782002797110138147684916 : Int) * 7) * (443415420361128468086399345828484076418793448125 : Int) = (63345290452790667868131380566506067598290001287 : Int) * 7 * 63345060051589781155199906546926296631256206875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH4)) = N3.frac (63345290452790667868131380566506067598290001287) (443415420361128468086399345828484076418793448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443415420361128468086399345828484076418793448125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (443415420361128468086399345828484076418793448125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63345290452790667868131380566506067598290001287 : Int) * 443415420361128468086399345828484076418793448125 = (63345290452790667868131380566506067598290001287 : Int) * 443415420361128468086399345828484076418793448125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH4)) = q11EdgeS005G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 3 2 q11EdgeS005G004082F02LogH4 q11EdgeS005G004082F02LogH3 q11EdgeS005G004082F02LogH4_exact hBridge32
theorem q11EdgeS005G004082F02LogH2_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 2 4 = q11EdgeS005G004082F02LogH2 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH2 = N3.frac (961400252951362816300093982399856968031575172985347123168892377576736) (4806985207878223959845830466736297348825681172802711197877910707671875) := by simp only [q11EdgeS005G004082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH3 = N3.frac (63345290452790667868131380566506067598290001287) (443415420361128468086399345828484076418793448125) := by simp only [q11EdgeS005G004082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (443415420361128468086399345828484076418793448125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (63345290452790667868131380566506067598290001287 : Int) * (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) = (3211375718024330927889052597498266438938424804883593310236042361 : Int) * 75885715539038032364025 * 443415420361128468086399345828484076418793448125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH3) = N3.frac (3211375718024330927889052597498266438938424804883593310236042361) (4806985207878223959845830466736297348825681172802711197877910707671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4806985207878223959845830466736297348825681172802711197877910707671875 + (3211375718024330927889052597498266438938424804883593310236042361 : Int) * 5) * (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) = (961400252951362816300093982399856968031575172985347123168892377576736 : Int) * 5 * 4806985207878223959845830466736297348825681172802711197877910707671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH3)) = N3.frac (961400252951362816300093982399856968031575172985347123168892377576736) (4806985207878223959845830466736297348825681172802711197877910707671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (961400252951362816300093982399856968031575172985347123168892377576736 : Int) * 4806985207878223959845830466736297348825681172802711197877910707671875 = (961400252951362816300093982399856968031575172985347123168892377576736 : Int) * 4806985207878223959845830466736297348825681172802711197877910707671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH3)) = q11EdgeS005G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 2 3 q11EdgeS005G004082F02LogH3 q11EdgeS005G004082F02LogH2 q11EdgeS005G004082F02LogH3_exact hBridge32
theorem q11EdgeS005G004082F02LogH1_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 1 5 = q11EdgeS005G004082F02LogH1 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH1 = N3.frac (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081) (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875) := by simp only [q11EdgeS005G004082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH2 = N3.frac (961400252951362816300093982399856968031575172985347123168892377576736) (4806985207878223959845830466736297348825681172802711197877910707671875) := by simp only [q11EdgeS005G004082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4806985207878223959845830466736297348825681172802711197877910707671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (961400252951362816300093982399856968031575172985347123168892377576736 : Int) * (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) = (341176460616593207498719939524728208106611197677931771228455614423993467425860981607456 : Int) * 75885715539038032364025 * 4806985207878223959845830466736297348825681172802711197877910707671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH2) = N3.frac (341176460616593207498719939524728208106611197677931771228455614423993467425860981607456) (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 + (341176460616593207498719939524728208106611197677931771228455614423993467425860981607456 : Int) * 3) * (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) = (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081 : Int) * 3 * 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH2)) = N3.frac (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081) (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081 : Int) * 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 = (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081 : Int) * 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH2)) = q11EdgeS005G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 1 4 q11EdgeS005G004082F02LogH2 q11EdgeS005G004082F02LogH1 q11EdgeS005G004082F02LogH2_exact hBridge32
theorem q11EdgeS005G004082F02LogH0_exact : hsum (q11EdgeS005G004082F02LogY ^ 2) 0 6 = q11EdgeS005G004082F02LogH0 := by
  have hBridge1 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge8 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F02LogH0 = N3.frac (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076) (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875) := by simp only [q11EdgeS005G004082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F02LogH1 = N3.frac (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081) (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875) := by simp only [q11EdgeS005G004082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (354874527616598521 : Int) * (121594178538264118653435386721766723376973055841752886612693126474219333229569508231066373081 : Int) * (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) = (43150676669694821157113357257025817584447556024844354176439345386557045184968447146080998094698259581578813201 : Int) * 75885715539038032364025 * 364781512085410506180683664005481595946294847691665626042765694055814727708306247110254296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH1) = N3.frac (43150676669694821157113357257025817584447556024844354176439345386557045184968447146080998094698259581578813201) (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 + (43150676669694821157113357257025817584447556024844354176439345386557045184968447146080998094698259581578813201 : Int) * 1) * (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) = (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076 : Int) * 1 * 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH1)) = N3.frac (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076) (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076 : Int) * 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 = (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076 : Int) * 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F02LogY ^ 2) * q11EdgeS005G004082F02LogH1)) = q11EdgeS005G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 0 5 q11EdgeS005G004082F02LogH1 q11EdgeS005G004082F02LogH0 q11EdgeS005G004082F02LogH1_exact hBridge32
theorem q11EdgeS005G004082F02LogP0_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F02LogP0 := by
  have hBridge1 : q11EdgeS005G004082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082F02LogP1_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F02LogP1 := by
  have hBridge1 : q11EdgeS005G004082F02LogP1 = N3.frac (354874527616598521) (75885715539038032364025) := by simp only [q11EdgeS005G004082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (354874527616598521 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 1 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP0 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354874527616598521 : Int) * 75885715539038032364025 = (354874527616598521 : Int) * 75885715539038032364025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP0 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 0 q11EdgeS005G004082F02LogP0 q11EdgeS005G004082F02LogP1 q11EdgeS005G004082F02LogP0_exact hBridge19
theorem q11EdgeS005G004082F02LogP2_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F02LogP2 := by
  have hBridge1 : q11EdgeS005G004082F02LogP2 = N3.frac (125935930351103946357742870099387441) (5758641822871798286836355140629663330114200625) := by simp only [q11EdgeS005G004082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP1 = N3.frac (354874527616598521) (75885715539038032364025) := by simp only [q11EdgeS005G004082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5758641822871798286836355140629663330114200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (354874527616598521 : Int) * (354874527616598521 : Int) * (5758641822871798286836355140629663330114200625 : Int) = (125935930351103946357742870099387441 : Int) * 75885715539038032364025 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP1 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (125935930351103946357742870099387441) (5758641822871798286836355140629663330114200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5758641822871798286836355140629663330114200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5758641822871798286836355140629663330114200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125935930351103946357742870099387441 : Int) * 5758641822871798286836355140629663330114200625 = (125935930351103946357742870099387441 : Int) * 5758641822871798286836355140629663330114200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP1 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 1 q11EdgeS005G004082F02LogP1 q11EdgeS005G004082F02LogP2 q11EdgeS005G004082F02LogP1_exact hBridge19
theorem q11EdgeS005G004082F02LogP3_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F02LogP3 := by
  have hBridge1 : q11EdgeS005G004082F02LogP3 = N3.frac (44691453793304865286787077855590151716192826126574761) (436998655261656723622348224248754304438698288436610108897991882515625) := by simp only [q11EdgeS005G004082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP2 = N3.frac (125935930351103946357742870099387441) (5758641822871798286836355140629663330114200625) := by simp only [q11EdgeS005G004082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (5758641822871798286836355140629663330114200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (436998655261656723622348224248754304438698288436610108897991882515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125935930351103946357742870099387441 : Int) * (354874527616598521 : Int) * (436998655261656723622348224248754304438698288436610108897991882515625 : Int) = (44691453793304865286787077855590151716192826126574761 : Int) * 5758641822871798286836355140629663330114200625 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP2 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (44691453793304865286787077855590151716192826126574761) (436998655261656723622348224248754304438698288436610108897991882515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436998655261656723622348224248754304438698288436610108897991882515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (436998655261656723622348224248754304438698288436610108897991882515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44691453793304865286787077855590151716192826126574761 : Int) * 436998655261656723622348224248754304438698288436610108897991882515625 = (44691453793304865286787077855590151716192826126574761 : Int) * 436998655261656723622348224248754304438698288436610108897991882515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP2 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 2 q11EdgeS005G004082F02LogP2 q11EdgeS005G004082F02LogP3 q11EdgeS005G004082F02LogP2_exact hBridge19
theorem q11EdgeS005G004082F02LogP4_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F02LogP4 := by
  have hBridge1 : q11EdgeS005G004082F02LogP4 = N3.frac (15859858553398104145738903241651882443810906542831568780469203428528481) (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625) := by simp only [q11EdgeS005G004082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP3 = N3.frac (44691453793304865286787077855590151716192826126574761) (436998655261656723622348224248754304438698288436610108897991882515625) := by simp only [q11EdgeS005G004082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (436998655261656723622348224248754304438698288436610108897991882515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44691453793304865286787077855590151716192826126574761 : Int) * (354874527616598521 : Int) * (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 : Int) = (15859858553398104145738903241651882443810906542831568780469203428528481 : Int) * 436998655261656723622348224248754304438698288436610108897991882515625 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP3 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (15859858553398104145738903241651882443810906542831568780469203428528481) (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15859858553398104145738903241651882443810906542831568780469203428528481 : Int) * 33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 = (15859858553398104145738903241651882443810906542831568780469203428528481 : Int) * 33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP3 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 3 q11EdgeS005G004082F02LogP3 q11EdgeS005G004082F02LogP4 q11EdgeS005G004082F02LogP3_exact hBridge19
theorem q11EdgeS005G004082F02LogP5_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F02LogP5 := by
  have hBridge1 : q11EdgeS005G004082F02LogP5 = N3.frac (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601) (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625) := by simp only [q11EdgeS005G004082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP4 = N3.frac (15859858553398104145738903241651882443810906542831568780469203428528481) (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625) := by simp only [q11EdgeS005G004082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15859858553398104145738903241651882443810906542831568780469203428528481 : Int) * (354874527616598521 : Int) * (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 : Int) = (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601 : Int) * 33161955644128227834607605818680145086026804335605966003887790368710429791664204282750390625 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP4 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601) (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601 : Int) * 2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 = (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601 : Int) * 2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP4 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 4 q11EdgeS005G004082F02LogP4 q11EdgeS005G004082F02LogP5 q11EdgeS005G004082F02LogP4_exact hBridge19
theorem q11EdgeS005G004082F02LogP6_exact : (q11EdgeS005G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F02LogP6 := by
  have hBridge1 : q11EdgeS005G004082F02LogP6 = N3.frac (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121) (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625) := by simp only [q11EdgeS005G004082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F02LogP5 = N3.frac (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601) (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625) := by simp only [q11EdgeS005G004082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge10 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge9.trans hBridge8
  have hInt11 : (2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5628259812203221778710302893846554671871655848548228789616143866912907520982277590976601 : Int) * (354874527616598521 : Int) * (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 : Int) = (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121 : Int) * 2516518732728511440666053102956986636383008508963957811725732642363245236441216523645232445437725948759460947265625 * 75885715539038032364025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F02LogP5 * (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121) (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121 : Int) * 190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 = (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121 : Int) * 190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F02LogP5 * (q11EdgeS005G004082F02LogY ^ 2)) = q11EdgeS005G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02LogY ^ 2) 5 q11EdgeS005G004082F02LogP5 q11EdgeS005G004082F02LogP6 q11EdgeS005G004082F02LogP5_exact hBridge19
def q11EdgeS005G004082F02LogPositive : QI := ⟨((1526624474185 : Rat) / 549755813888), ((763312237093 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082F02LogPositive_exact : logPos q11EdgeS005G004082F02LogArgument q11EdgeS005G004082F02LogK = q11EdgeS005G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082F02LogArgument q11EdgeS005G004082F02LogK q11EdgeS005G004082F02LogDown q11EdgeS005G004082F02LogUp q11EdgeS005G004082F02LogY q11EdgeS005G004082F02LogH0 q11EdgeS005G004082F02LogP6 q11EdgeS005G004082F02LogPositive
    q11EdgeS005G004082F02LogDown_exact q11EdgeS005G004082F02LogUp_exact q11EdgeS005G004082F02LogY_exact q11EdgeS005G004082F02LogH0_exact q11EdgeS005G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02LogDown = N3.frac (138034666933) (137438953472) := by simp only [q11EdgeS005G004082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F02LogUp = N3.frac (1104277335465) (1099511627776) := by simp only [q11EdgeS005G004082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F02LogY = N3.frac (595713461) (275473620405) := by simp only [q11EdgeS005G004082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082F02LogH0 = N3.frac (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076) (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875) := by simp only [q11EdgeS005G004082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F02LogP6 = N3.frac (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121) (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625) := by simp only [q11EdgeS005G004082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (138034666933 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (275473620405 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 275473620405 ≤ (595713461 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (595713461 : Int) * (27681749210690295542147741245884110026030678046159560773337235505341084157898566728544702980813080134613651998735076 : Int) * (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) = (16490390628834334156525702310918075188511535311054429706524561083058821229194025672800812505917176561061044530016039746058036 : Int) * 275473620405 * 27681706060013625847326584132526853000213093598603535928983059065995697600853381760097556899814985436354070419921875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0) = N3.frac (16490390628834334156525702310918075188511535311054429706524561083058821229194025672800812505917176561061044530016039746058036) (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16490390628834334156525702310918075188511535311054429706524561083058821229194025672800812505917176561061044530016039746058036 : Int) * (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) = (32980781257668668313051404621836150377023070622108859413049122166117642458388051345601625011834353122122089060032079492116072 : Int) * 1 * 7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) = N3.frac (32980781257668668313051404621836150377023070622108859413049122166117642458388051345601625011834353122122089060032079492116072) (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (52606598051113099916095454890579751366838116243586582530449619920474798973023402831075253075497080905450622041610506194248036134950882158497314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (595713461 : Int) * (1997326042159103832604161709668289351567899685582039626438649435181603472765047948727969577750342122207121 : Int) * (52606598051113099916095454890579751366838116243586582530449619920474798973023402831075253075497080905450622041610506194248036134950882158497314453125 : Int) = (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 275473620405 * 190967824700496297657810044893469956161257052483927412993153455703844344198789137887561256250361730186919971922930106938956052578369140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) = N3.frac (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781) (52606598051113099916095454890579751366838116243586582530449619920474798973023402831075253075497080905450622041610506194248036134950882158497314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (275473620405 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (595713461 : Int) * (595713461 : Int) * (75885715539038032364025 : Int) = (354874527616598521 : Int) * 275473620405 * 275473620405 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) = N3.frac (354874527616598521) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082F02LogY ^ 2) = (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogY) := pow_two q11EdgeS005G004082F02LogY
  have hBridge38 : (q11EdgeS005G004082F02LogY ^ 2) = N3.frac (354874527616598521) (75885715539038032364025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 75885715539038032364025 - (354874527616598521 : Int) * 1) * (75885715539038032364025 : Int) = (75885360664510415765504 : Int) * 1 * 75885715539038032364025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2)) = N3.frac (75885360664510415765504) (75885715539038032364025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (52606598051113099916095454890579751366838116243586582530449619920474798973023402831075253075497080905450622041610506194248036134950882158497314453125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (75885715539038032364025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (52606352039838114952191482635626516871651964758521111425084485900262355496106801554427767710654610198141954070299275991409234983946865868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (75885360664510415765504 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 75885715539038032364025 * (52606352039838114952191482635626516871651964758521111425084485900262355496106801554427767710654610198141954070299275991409234983946865868800000000000 : Int) = (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 52606598051113099916095454890579751366838116243586582530449619920474798973023402831075253075497080905450622041610506194248036134950882158497314453125 * (75885360664510415765504 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))) = N3.frac (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781) (52606352039838114952191482635626516871651964758521111425084485900262355496106801554427767710654610198141954070299275991409234983946865868800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (52606352039838114952191482635626516871651964758521111425084485900262355496106801554427767710654610198141954070299275991409234983946865868800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * (26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 : Int) = (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 1 * 52606352039838114952191482635626516871651964758521111425084485900262355496106801554427767710654610198141954070299275991409234983946865868800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2)))) = N3.frac (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781) (26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G004082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G004082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G004082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1104277335465 : Int) * 137438953472 - (138034666933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1104277335464 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (138034666933 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1104277335464 : Int) = (1 : Int) * 1099511627776 * (138034666933 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) / q11EdgeS005G004082F02LogDown) = N3.frac (1) (1104277335464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((32980781257668668313051404621836150377023070622108859413049122166117642458388051345601625011834353122122089060032079492116072 : Int) * 26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 - (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375) * (96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000 : Int) = (417126413455918720243507871217868170988281199073295533309537464447451903220131777334415170941980485928584759846460268164827898317994503744081158851 : Int) * 7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 * 26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) = N3.frac (417126413455918720243507871217868170988281199073295533309537464447451903220131777334415170941980485928584759846460268164827898317994503744081158851) (96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((417126413455918720243507871217868170988281199073295533309537464447451903220131777334415170941980485928584759846460268164827898317994503744081158851 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000) * (941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000 : Int) = (2615423699060669051074094004994848827867101663291273172600685176836303708011914035495947866992814208323292009528900560291760736758894656620534301868458579371 : Int) * 96444978739703210745684384831981947598028602057288704279321557483814318409529136183117574136200118696593582462215339317583597470569254092800000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogK : Rat) * L2.lo)) = N3.frac (2615423699060669051074094004994848827867101663291273172600685176836303708011914035495947866992814208323292009528900560291760736758894656620534301868458579371) (941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((32980781257668668313051404621836150377023070622108859413049122166117642458388051345601625011834353122122089060032079492116072 : Int) * 26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 + (1189834009320031656778989815070173811571959298198888625304914959197728168290485953367689304664364899554089009755781 : Int) * 7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375) * (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) = (250275848073551232146104722730726137862609727583267147540908787433242058552991141510600444191008761561091334046070978731837262196354740238091620747 : Int) * 7625579787338981715794139921388998516849937130092445894591458250821792644260653691041665165187521912824804482034197543505859375 * 26303176019919057476095741317813258435825982379260555712542242950131177748053400777213883855327305099070977035149637995704617491973432934400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) = N3.frac (250275848073551232146104722730726137862609727583267147540908787433242058552991141510600444191008761561091334046070978731837262196354740238091620747) (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1104277335464 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((250275848073551232146104722730726137862609727583267147540908787433242058552991141510600444191008761561091334046070978731837262196354740238091620747 : Int) * 1104277335464 + (1 : Int) * 57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000) * (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) = (250275848125953817425560020867170614071911742821767923402353831551513700902157484760509035715177785653671884962656415896527019001092665358091620747 : Int) * 57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 * 1104277335464 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) / q11EdgeS005G004082F02LogDown)) = N3.frac (250275848125953817425560020867170614071911742821767923402353831551513700902157484760509035715177785653671884962656415896527019001092665358091620747) (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((250275848125953817425560020867170614071911742821767923402353831551513700902157484760509035715177785653671884962656415896527019001092665358091620747 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000) * (2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000 : Int) = (7846271097184565873217932564159924287178872643534686084093652210089991956518185961776955627215398651382766810177603074423595436737602562511692923152532291327 : Int) * 57866987243821926447410630899189168558817161234373222567592934490288591045717481709870544481720071217956149477329203590550158482341552455680000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) / q11EdgeS005G004082F02LogDown)) + ((q11EdgeS005G004082F02LogK : Rat) * L2.hi)) = N3.frac (7846271097184565873217932564159924287178872643534686084093652210089991956518185961776955627215398651382766810177603074423595436737602562511692923152532291327) (2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3053248948370 : Int) * 941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000 ≤ (2615423699060669051074094004994848827867101663291273172600685176836303708011914035495947866992814208323292009528900560291760736758894656620534301868458579371 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2615423699060669051074094004994848827867101663291273172600685176836303708011914035495947866992814208323292009528900560291760736758894656620534301868458579371 : Int) * 1099511627776 < ((3053248948370 : Int)+1) * 941845495504914167438324070624823707011998066965710002727749584802874203218057970538257559923829284146421703732571673023277319048527872000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogK : Rat) * L2.lo))) = N3.frac (3053248948370) 1099511627776 := root129_rdn_cert (3053248948370 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3053248948372 : Int)-1) * 2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000 < (7846271097184565873217932564159924287178872643534686084093652210089991956518185961776955627215398651382766810177603074423595436737602562511692923152532291327 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7846271097184565873217932564159924287178872643534686084093652210089991956518185961776955627215398651382766810177603074423595436737602562511692923152532291327 : Int) * 1099511627776 ≤ (3053248948372 : Int) * 2825536486514742502314972211874471121035994200897130008183248754408622609654173911614772679771487852439265111197715019069831957145583616000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) / q11EdgeS005G004082F02LogDown)) + ((q11EdgeS005G004082F02LogK : Rat) * L2.hi))) = N3.frac (3053248948372) 1099511627776 := root129_rup_cert (3053248948372 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082F02LogPositive.lo = N3.frac (1526624474185) (549755813888) := by simp only [q11EdgeS005G004082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082F02LogPositive.hi = N3.frac (763312237093) (274877906944) := by simp only [q11EdgeS005G004082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3053248948370 : Int) * 549755813888 = (1526624474185 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogK : Rat) * L2.lo))) = q11EdgeS005G004082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3053248948372 : Int) * 274877906944 = (763312237093 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F02LogY * q11EdgeS005G004082F02LogP6) / ((1 : Rat) - (q11EdgeS005G004082F02LogY ^ 2))))) + ((q11EdgeS005G004082F02LogUp - q11EdgeS005G004082F02LogDown) / q11EdgeS005G004082F02LogDown)) + ((q11EdgeS005G004082F02LogK : Rat) * L2.hi))) = q11EdgeS005G004082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082F02LogValue : QI := ⟨((1526624474185 : Rat) / 549755813888), ((763312237093 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082F02LogValue_exact : logI q11EdgeS005G004082F02LogArgument = q11EdgeS005G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082F02LogArgument q11EdgeS005G004082F02LogK q11EdgeS005G004082F02LogPositive q11EdgeS005G004082F02LogValue q11EdgeS005G004082F02LogK_exact q11EdgeS005G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02LogArgument = N3.frac (4577968802473673250737682587579858971452281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (4577968802473673250737682587579858971452281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F02LogPositive.lo = N3.frac (1526624474185) (549755813888) := by simp only [q11EdgeS005G004082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082F02LogPositive.hi = N3.frac (763312237093) (274877906944) := by simp only [q11EdgeS005G004082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082F02LogValue.lo = N3.frac (1526624474185) (549755813888) := by simp only [q11EdgeS005G004082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082F02LogValue.hi = N3.frac (763312237093) (274877906944) := by simp only [q11EdgeS005G004082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1526624474185 : Int) * 549755813888 = (1526624474185 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F02LogPositive.lo = q11EdgeS005G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (763312237093 : Int) * 274877906944 = (763312237093 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082F02LogPositive.hi = q11EdgeS005G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082F02AtanMagnitude : Rat := ((2053141427631101057909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082F02AtanReduced : Rat := ((602145398237500000000 : Rat) / 2053141427631101057909)
def q11EdgeS005G004082F02AtanRatio : Rat := ((355440165318898942091 : Rat) / 8814711108761904231636)
def q11EdgeS005G004082F02AtanDown : Rat := ((5542022165 : Rat) / 137438953472)
def q11EdgeS005G004082F02AtanUp : Rat := ((44336177321 : Rat) / 1099511627776)
def q11EdgeS005G004082F02AtanIndex : Nat := 1
theorem q11EdgeS005G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082F02AtanArgument = q11EdgeS005G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082F02AtanArgument = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (2053141427631101057909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082F02AtanMagnitude = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2053141427631101057909 : Int) * 602145398237500000000 = (2053141427631101057909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F02AtanArgument = q11EdgeS005G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082F02AtanMagnitude = q11EdgeS005G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G004082F02AtanMagnitude = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (2053141427631101057909 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (2053141427631101057909 : Int) = (602145398237500000000 : Int) * 1 * (2053141427631101057909 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082F02AtanMagnitude) = N3.frac (602145398237500000000) (2053141427631101057909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082F02AtanReduced = N3.frac (602145398237500000000) (2053141427631101057909) := by simp only [q11EdgeS005G004082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 2053141427631101057909 = (602145398237500000000 : Int) * 2053141427631101057909 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082F02AtanMagnitude) = q11EdgeS005G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082F02AtanIndex_exact : atIdx q11EdgeS005G004082F02AtanReduced = q11EdgeS005G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G004082F02AtanReduced = N3.frac (602145398237500000000) (2053141427631101057909) := by simp only [q11EdgeS005G004082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2053141427631101057909 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2053141427631101057909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2053141427631101057909 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (602145398237500000000 : Int) * 8 < (3 : Int) * 2053141427631101057909 := by decide +kernel
  have hBridge25 : q11EdgeS005G004082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G004082F02AtanIndex]
theorem q11EdgeS005G004082F02AtanRatio_exact : (q11EdgeS005G004082F02AtanReduced - (q11EdgeS005G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082F02AtanReduced * ((q11EdgeS005G004082F02AtanIndex : Rat) / 4)) = q11EdgeS005G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G004082F02AtanReduced = N3.frac (602145398237500000000) (2053141427631101057909) := by simp only [q11EdgeS005G004082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G004082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G004082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8212565710524404231636 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 4 - (1 : Int) * 2053141427631101057909) * (8212565710524404231636 : Int) = (355440165318898942091 : Int) * 2053141427631101057909 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082F02AtanReduced - ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (355440165318898942091) (8212565710524404231636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (1 : Int) * (2053141427631101057909 : Int) = (150536349559375000000 : Int) * 2053141427631101057909 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F02AtanReduced * ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (150536349559375000000) (2053141427631101057909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2053141427631101057909 + (150536349559375000000 : Int) * 1) * (2053141427631101057909 : Int) = (2203677777190476057909 : Int) * 1 * 2053141427631101057909 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082F02AtanReduced * ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2203677777190476057909) (2053141427631101057909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8212565710524404231636 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2053141427631101057909 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8814711108761904231636 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2203677777190476057909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (355440165318898942091 : Int) * 2053141427631101057909 * (8814711108761904231636 : Int) = (355440165318898942091 : Int) * 8212565710524404231636 * (2203677777190476057909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082F02AtanReduced - ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F02AtanReduced * ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (355440165318898942091) (8814711108761904231636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082F02AtanRatio = N3.frac (355440165318898942091) (8814711108761904231636) := by simp only [q11EdgeS005G004082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8814711108761904231636 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8814711108761904231636 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (355440165318898942091 : Int) * 8814711108761904231636 = (355440165318898942091 : Int) * 8814711108761904231636 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082F02AtanReduced - ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F02AtanReduced * ((q11EdgeS005G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082F02AtanDown_exact : rdn q11EdgeS005G004082F02AtanRatio = q11EdgeS005G004082F02AtanDown := by
  have hBridge1 : q11EdgeS005G004082F02AtanRatio = N3.frac (355440165318898942091) (8814711108761904231636) := by simp only [q11EdgeS005G004082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8814711108761904231636 : Nat) := by decide +kernel
  have hInt3 : (44336177320 : Int) * 8814711108761904231636 ≤ (355440165318898942091 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (355440165318898942091 : Int) * 1099511627776 < ((44336177320 : Int)+1) * 8814711108761904231636 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082F02AtanRatio) = N3.frac (44336177320) 1099511627776 := root129_rdn_cert (44336177320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44336177320 : Int) * 137438953472 = (5542022165 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082F02AtanRatio) = q11EdgeS005G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082F02AtanUp_exact : rup q11EdgeS005G004082F02AtanRatio = q11EdgeS005G004082F02AtanUp := by
  have hBridge1 : q11EdgeS005G004082F02AtanRatio = N3.frac (355440165318898942091) (8814711108761904231636) := by simp only [q11EdgeS005G004082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8814711108761904231636 : Nat) := by decide +kernel
  have hInt3 : ((44336177321 : Int)-1) * 8814711108761904231636 < (355440165318898942091 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (355440165318898942091 : Int) * 1099511627776 ≤ (44336177321 : Int) * 8814711108761904231636 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082F02AtanRatio) = N3.frac (44336177321) 1099511627776 := root129_rup_cert (44336177321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F02AtanUp = N3.frac (44336177321) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44336177321 : Int) * 1099511627776 = (44336177321 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082F02AtanRatio) = q11EdgeS005G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082F02AtanH0 : Rat := ((1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G004082F02AtanH1 : Rat := ((29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G004082F02AtanH2 : Rat := ((4665392844613852898239981744083801260752270246980145193676250892702797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G004082F02AtanH3 : Rat := ((35279766640111809908578726696656258479360869519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G004082F02AtanH4 : Rat := ((207507699159168227817599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F02AtanP1 : Rat := ((30714009677351287225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G004082F02AtanP2 : Rat := ((943350390460428522785236355364448200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G004082F02AtanP3 : Rat := ((28974073021734717075260074819475947846006578320178799515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G004082F02AtanP4 : Rat := ((889909959181842953285147628744656518047619434004698430922989934688800250390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G004082F02AtanP5 : Rat := ((27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G004082F02AtanP6 : Rat := ((839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G004082F02AtanH6_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 6 0 = q11EdgeS005G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082F02AtanH5_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 5 1 = q11EdgeS005G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-30714009677351287225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH6)) = q11EdgeS005G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 5 0 q11EdgeS005G004082F02AtanH6 q11EdgeS005G004082F02AtanH5 q11EdgeS005G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0917acb0a0109b1d : q11EdgeS005G004082F02AtanH4 = N3.frac (207507699159168227817599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanH4_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 4 2 = q11EdgeS005G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH4 = N3.frac (207507699159168227817599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0917acb0a0109b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30714009677351287225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-30714009677351287225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH5) = N3.frac (-30714009677351287225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-30714009677351287225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207507699159168227817599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH5)) = N3.frac (207507699159168227817599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207507699159168227817599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207507699159168227817599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH5)) = q11EdgeS005G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 4 1 q11EdgeS005G004082F02AtanH5 q11EdgeS005G004082F02AtanH4 q11EdgeS005G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f426d4d917cf124e : q11EdgeS005G004082F02AtanH3 = N3.frac (35279766640111809908578726696656258479360869519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanH3_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 3 3 = q11EdgeS005G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH3 = N3.frac (35279766640111809908578726696656258479360869519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f426d4d917cf124e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH4 = N3.frac (207507699159168227817599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0917acb0a0109b1d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-30714009677351287225 : Int) * (207507699159168227817599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6373393480099592516264435316963735158872775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH4) = N3.frac (-6373393480099592516264435316963735158872775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6373393480099592516264435316963735158872775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35279766640111809908578726696656258479360869519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH4)) = N3.frac (35279766640111809908578726696656258479360869519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35279766640111809908578726696656258479360869519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35279766640111809908578726696656258479360869519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH4)) = q11EdgeS005G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 3 2 q11EdgeS005G004082F02AtanH4 q11EdgeS005G004082F02AtanH3 q11EdgeS005G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30d40acb02fee6a6 : q11EdgeS005G004082F02AtanH2 = N3.frac (4665392844613852898239981744083801260752270246980145193676250892702797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanH2_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 2 4 = q11EdgeS005G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH2 = N3.frac (4665392844613852898239981744083801260752270246980145193676250892702797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_30d40acb02fee6a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH3 = N3.frac (35279766640111809908578726696656258479360869519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f426d4d917cf124e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30714009677351287225 : Int) * (35279766640111809908578726696656258479360869519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1083583093999089237215723948469950691073004845001797734989916594775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH3) = N3.frac (-1083583093999089237215723948469950691073004845001797734989916594775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1083583093999089237215723948469950691073004845001797734989916594775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665392844613852898239981744083801260752270246980145193676250892702797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH3)) = N3.frac (4665392844613852898239981744083801260752270246980145193676250892702797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665392844613852898239981744083801260752270246980145193676250892702797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665392844613852898239981744083801260752270246980145193676250892702797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH3)) = q11EdgeS005G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 2 3 q11EdgeS005G004082F02AtanH3 q11EdgeS005G004082F02AtanH2 q11EdgeS005G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fbc43b133190c21b : q11EdgeS005G004082F02AtanH1 = N3.frac (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanH1_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 1 5 = q11EdgeS005G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH1 = N3.frac (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fbc43b133190c21b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH2 = N3.frac (4665392844613852898239981744083801260752270246980145193676250892702797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_30d40acb02fee6a6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30714009677351287225 : Int) * (4665392844613852898239981744083801260752270246980145193676250892702797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-28658584195623065630143310427454827998523977475561705186589825791747442693493581461573665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH2) = N3.frac (-28658584195623065630143310427454827998523977475561705186589825791747442693493581461573665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-28658584195623065630143310427454827998523977475561705186589825791747442693493581461573665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH2)) = N3.frac (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH2)) = q11EdgeS005G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 1 4 q11EdgeS005G004082F02AtanH2 q11EdgeS005G004082F02AtanH1 q11EdgeS005G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b71a842ad1bced57 : q11EdgeS005G004082F02AtanH0 = N3.frac (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanH0_exact : hsum (-q11EdgeS005G004082F02AtanDown ^ 2) 0 6 = q11EdgeS005G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge8 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (-30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F02AtanH0 = N3.frac (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b71a842ad1bced57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F02AtanH1 = N3.frac (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fbc43b133190c21b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30714009677351287225 : Int) * (29381048324133519804870541315982942372182050956076392913372687911762132572639680114061225951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-902409802558162746860240722413063920729272344643896183767751632183911418885526004868985661781653779371424775975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH1) = N3.frac (-902409802558162746860240722413063920729272344643896183767751632183911418885526004868985661781653779371424775975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-902409802558162746860240722413063920729272344643896183767751632183911418885526004868985661781653779371424775975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH1)) = N3.frac (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F02AtanDown ^ 2)) * q11EdgeS005G004082F02AtanH1)) = q11EdgeS005G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F02AtanDown ^ 2) 0 5 q11EdgeS005G004082F02AtanH1 q11EdgeS005G004082F02AtanH0 q11EdgeS005G004082F02AtanH1_exact hBridge33
theorem q11EdgeS005G004082F02AtanP0_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb13c4cbf6d512c2 : q11EdgeS005G004082F02AtanP1 = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP1_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP1 = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb13c4cbf6d512c2
  have hBridge2 : q11EdgeS005G004082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP0 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30714009677351287225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (30714009677351287225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP0 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 0 q11EdgeS005G004082F02AtanP0 q11EdgeS005G004082F02AtanP1 q11EdgeS005G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0111398aeb2d45d5 : q11EdgeS005G004082F02AtanP2 = N3.frac (943350390460428522785236355364448200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP2_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP2 = N3.frac (943350390460428522785236355364448200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0111398aeb2d45d5
  have hBridge2 : q11EdgeS005G004082F02AtanP1 = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb13c4cbf6d512c2
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30714009677351287225 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (943350390460428522785236355364448200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP1 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (943350390460428522785236355364448200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (943350390460428522785236355364448200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (943350390460428522785236355364448200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP1 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 1 q11EdgeS005G004082F02AtanP1 q11EdgeS005G004082F02AtanP2 q11EdgeS005G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6169890c5c064038 : q11EdgeS005G004082F02AtanP3 = N3.frac (28974073021734717075260074819475947846006578320178799515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP3_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP3 = N3.frac (28974073021734717075260074819475947846006578320178799515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6169890c5c064038
  have hBridge2 : q11EdgeS005G004082F02AtanP2 = N3.frac (943350390460428522785236355364448200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0111398aeb2d45d5
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (943350390460428522785236355364448200625 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (28974073021734717075260074819475947846006578320178799515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP2 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (28974073021734717075260074819475947846006578320178799515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28974073021734717075260074819475947846006578320178799515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (28974073021734717075260074819475947846006578320178799515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP2 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 2 q11EdgeS005G004082F02AtanP2 q11EdgeS005G004082F02AtanP3 q11EdgeS005G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0cd943d641692b5 : q11EdgeS005G004082F02AtanP4 = N3.frac (889909959181842953285147628744656518047619434004698430922989934688800250390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP4_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP4 = N3.frac (889909959181842953285147628744656518047619434004698430922989934688800250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0cd943d641692b5
  have hBridge2 : q11EdgeS005G004082F02AtanP3 = N3.frac (28974073021734717075260074819475947846006578320178799515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6169890c5c064038
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28974073021734717075260074819475947846006578320178799515625 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (889909959181842953285147628744656518047619434004698430922989934688800250390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP3 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (889909959181842953285147628744656518047619434004698430922989934688800250390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889909959181842953285147628744656518047619434004698430922989934688800250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (889909959181842953285147628744656518047619434004698430922989934688800250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP3 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 3 q11EdgeS005G004082F02AtanP3 q11EdgeS005G004082F02AtanP4 q11EdgeS005G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2af16b46a821aba9 : q11EdgeS005G004082F02AtanP5 = N3.frac (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP5_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP5 = N3.frac (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2af16b46a821aba9
  have hBridge2 : q11EdgeS005G004082F02AtanP4 = N3.frac (889909959181842953285147628744656518047619434004698430922989934688800250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0cd943d641692b5
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (889909959181842953285147628744656518047619434004698430922989934688800250390625 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP4 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP4 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 4 q11EdgeS005G004082F02AtanP4 q11EdgeS005G004082F02AtanP5 q11EdgeS005G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e4c467360d9e7cfe : q11EdgeS005G004082F02AtanP6 = N3.frac (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanP6_exact : (q11EdgeS005G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G004082F02AtanP6 = N3.frac (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e4c467360d9e7cfe
  have hBridge2 : q11EdgeS005G004082F02AtanP5 = N3.frac (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2af16b46a821aba9
  have hBridge3 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5542022165 : Int) * (5542022165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (30714009677351287225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F02AtanDown ^ 2) = (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanDown) := pow_two q11EdgeS005G004082F02AtanDown
  have hBridge10 : (q11EdgeS005G004082F02AtanDown ^ 2) = N3.frac (30714009677351287225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27332703098282413469955136091082327801572749064636681119663010044566200196877439158617152822265625 : Int) * (30714009677351287225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F02AtanP5 * (q11EdgeS005G004082F02AtanDown ^ 2)) = N3.frac (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F02AtanP5 * (q11EdgeS005G004082F02AtanDown ^ 2)) = q11EdgeS005G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F02AtanDown ^ 2) 5 q11EdgeS005G004082F02AtanP5 q11EdgeS005G004082F02AtanP6 q11EdgeS005G004082F02AtanP5_exact hBridge19
def q11EdgeS005G004082F02AtanSeries : QI := ⟨((2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135 : Rat) / (9009 * 2 ^ 481)), ((2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G004082F02AtanShifted : QI := ⟨((7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082F02AtanPositive : QI := ⟨((34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082F02AtanValue : QI := ⟨((1413439766779 : Rat) / 1099511627776), ((1413439766781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a4d458074089c2d1 : q11EdgeS005G004082F02AtanSeries.lo = N3.frac (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ec5dd222fe69252 : q11EdgeS005G004082F02AtanSeries.hi = N3.frac (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanSeries_exact : atser q11EdgeS005G004082F02AtanRatio = q11EdgeS005G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082F02AtanRatio q11EdgeS005G004082F02AtanDown q11EdgeS005G004082F02AtanUp q11EdgeS005G004082F02AtanH0 q11EdgeS005G004082F02AtanP6 q11EdgeS005G004082F02AtanSeries
    q11EdgeS005G004082F02AtanDown_exact q11EdgeS005G004082F02AtanUp_exact q11EdgeS005G004082F02AtanH0_exact q11EdgeS005G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02AtanDown = N3.frac (5542022165) (137438953472) := by simp only [q11EdgeS005G004082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F02AtanUp = N3.frac (44336177321) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F02AtanH0 = N3.frac (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b71a842ad1bced57
  have hBridge7 : q11EdgeS005G004082F02AtanP6 = N3.frac (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e4c467360d9e7cfe
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (5542022165 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (5542022165 : Int) * (1665698560296402658426807654138397749489931086202264950305988555078160643491244292947162661959998530490586656112857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (9231338341371252502766292049426654305259315524055478027798412104479489593659138854942928646442714199346259572030686235475405 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) = N3.frac (9231338341371252502766292049426654305259315524055478027798412104479489593659138854942928646442714199346259572030686235475405) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5542022165 : Int) * (839496907468815558818261729951517730133125208770698564053030450831490785847715758296701498988391221766787734619140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) = N3.frac (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat)) = N3.frac (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((9231338341371252502766292049426654305259315524055478027798412104479489593659138854942928646442714199346259572030686235475405 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) - ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat))) = N3.frac (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((9231338341371252502766292049426654305259315524055478027798412104479489593659138854942928646442714199346259572030686235475405 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4652510468641129873267667714162555635788268307727463844515566993928064615161309047100102353782389228722968086109415177001953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2266875664316695432208399363340197099603886105299796376255149240894315178951097231932987704813169033469706761398585393255022507925151424245965153385 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) + ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat))) = N3.frac (2266875664316695432208399363340197099603886105299796376255149240894315178951097231932987704813169033469706761398585393255022507925151424245965153385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((44336177321 : Int) * 137438953472 - (5542022165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082F02AtanUp - q11EdgeS005G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2266875664316695432208399363340197099603886105299796376255149240894315178951097231932987704813169033469706761398585393255022507925151424245965153385 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) + ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F02AtanUp - q11EdgeS005G004082F02AtanDown)) = N3.frac (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082F02AtanSeries.lo = N3.frac (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d458074089c2d1
  have hBridge52 : q11EdgeS005G004082F02AtanSeries.hi = N3.frac (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ec5dd222fe69252
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) - ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat))) = q11EdgeS005G004082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanH0) + ((q11EdgeS005G004082F02AtanDown * q11EdgeS005G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F02AtanUp - q11EdgeS005G004082F02AtanDown)) = q11EdgeS005G004082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e2120e65b36b0e58 : q11EdgeS005G004082F02AtanShifted.lo = N3.frac (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6603e1cc856cc018 : q11EdgeS005G004082F02AtanShifted.hi = N3.frac (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanShifted_exact : atanS q11EdgeS005G004082F02AtanReduced = q11EdgeS005G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082F02AtanReduced q11EdgeS005G004082F02AtanRatio q11EdgeS005G004082F02AtanIndex q11EdgeS005G004082F02AtanSeries q11EdgeS005G004082F02AtanShifted
    q11EdgeS005G004082F02AtanIndex_exact q11EdgeS005G004082F02AtanRatio_exact q11EdgeS005G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F02AtanSeries.lo = N3.frac (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d458074089c2d1
  have hBridge9 : q11EdgeS005G004082F02AtanSeries.hi = N3.frac (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ec5dd222fe69252
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2266875664316695425760019853803591095254898653470494265052609366384050290452521378348690148199594694188964899056193922244988740577501988921258122135 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G004082F02AtanSeries.lo) = N3.frac (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2266875664367852385858236257691438179176253549440358524836649619058971000860615820578406469588525714531271573602779999170263539151739027574654133353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G004082F02AtanSeries.hi) = N3.frac (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082F02AtanShifted.lo = N3.frac (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2120e65b36b0e58
  have hBridge21 : q11EdgeS005G004082F02AtanShifted.hi = N3.frac (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6603e1cc856cc018
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G004082F02AtanSeries.lo) = q11EdgeS005G004082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G004082F02AtanSeries.hi) = q11EdgeS005G004082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94c7555266cb93e0 : q11EdgeS005G004082F02AtanPositive.lo = N3.frac (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18073b550e9b3799 : q11EdgeS005G004082F02AtanPositive.hi = N3.frac (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F02AtanPositive_exact : atanP q11EdgeS005G004082F02AtanMagnitude = q11EdgeS005G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082F02AtanMagnitude q11EdgeS005G004082F02AtanReduced q11EdgeS005G004082F02AtanShifted q11EdgeS005G004082F02AtanPositive
    q11EdgeS005G004082F02AtanReduced_exact q11EdgeS005G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02AtanMagnitude = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (2053141427631101057909 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082F02AtanShifted.lo = N3.frac (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2120e65b36b0e58
  have hBridge24 : q11EdgeS005G004082F02AtanShifted.hi = N3.frac (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6603e1cc856cc018
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7651497618230762365866461206741356033765039441049047473485051816470164677564460063269332573342453600289606139754913802176419916189043204026721003612752617982588541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F02AtanShifted.hi) = N3.frac (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7651497618206368826337275084492213301158427171770191767852843595347425071279147876824679912319771365416329417191846330863901642900255339477057281350570938901006723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F02AtanShifted.lo) = N3.frac (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082F02AtanPositive.lo = N3.frac (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94c7555266cb93e0
  have hBridge46 : q11EdgeS005G004082F02AtanPositive.hi = N3.frac (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18073b550e9b3799
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F02AtanShifted.hi) = q11EdgeS005G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F02AtanShifted.lo) = q11EdgeS005G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082F02AtanValue_exact : atanI q11EdgeS005G004082F02AtanArgument = q11EdgeS005G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082F02AtanArgument q11EdgeS005G004082F02AtanMagnitude q11EdgeS005G004082F02AtanPositive q11EdgeS005G004082F02AtanValue
    q11EdgeS005G004082F02AtanMagnitude_exact q11EdgeS005G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02AtanArgument = N3.frac (2053141427631101057909) (602145398237500000000) := by simp only [q11EdgeS005G004082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (2053141427631101057909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F02AtanPositive.lo = N3.frac (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94c7555266cb93e0
  have hBridge10 : q11EdgeS005G004082F02AtanPositive.hi = N3.frac (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18073b550e9b3799
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1413439766779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19171702492184265239179604183696440044991257613324333636482233061212924902979826344758860784569974094388318870345942173393219714370235755111144536928423523337109504 rfl
  have hInt13 : (34478794401162214233276848639126775448454562041765869921755179467267605957387536940482645231334494965115643153931029854443198671421072324864141642569997093721147779 : Int) * 1099511627776 < ((1413439766779 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7649274422981420426443878943140942508575790142173336630708838496084756900749487001783342815835718166524462675743947606331941659621452174351639463071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS005G004082F02AtanPositive.lo) = N3.frac (1413439766779) 1099511627776 := root129_rdn_cert (1413439766779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1413439766781 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19171706079422093440862087740460155040711288227719656713333785741539065573230509309244515431995225450504552285660892949693967619944503604664315079050480458705928191 rfl
  have hInt17 : (34478794401186607772940139645951746609389291726678912540155222927167833915008804484713786301375823766721630894496125787060280852440309638312431171702137212450043517 : Int) * 1099511627776 ≤ (1413439766781 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7649270835743592224761395386377227512855759527778013553857285815758616230498804037297688168410466810408229260428996830031193754047184324798468920949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS005G004082F02AtanPositive.hi) = N3.frac (1413439766781) 1099511627776 := root129_rup_cert (1413439766781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082F02AtanValue.lo = N3.frac (1413439766779) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082F02AtanValue.hi = N3.frac (1413439766781) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1413439766779 : Int) * 1099511627776 = (1413439766779 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082F02AtanPositive.lo) = q11EdgeS005G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1413439766781 : Int) * 1099511627776 = (1413439766781 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082F02AtanPositive.hi) = q11EdgeS005G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082F02 : EV := ⟨⟨((1618755823245 : Rat) / 549755813888), ((3237511646497 : Rat) / 1099511627776)⟩, ⟨((1526624474185 : Rat) / 1099511627776), ((763312237093 : Rat) / 549755813888)⟩, ⟨((1413439766779 : Rat) / 1099511627776), ((1413439766781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082F02AtU_exact : edge q11EdgeS005G004082F02U q11EdgeS005G004082Y = q11EdgeS005G004082F02 := by
  refine q11Edge082_exact q11EdgeS005G004082F02U q11EdgeS005G004082Y q11EdgeS005G004082F02LogArgument q11EdgeS005G004082F02AtanArgument q11EdgeS005G004082F02LogValue q11EdgeS005G004082F02AtanValue q11EdgeS005G004082F02
    q11EdgeS005G004082F02LogArgument_exact q11EdgeS005G004082F02AtanArgument_exact q11EdgeS005G004082F02LogValue_exact q11EdgeS005G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F02U = N3.frac (2053141427631101057909) (533749224457869205000) := by simp only [q11EdgeS005G004082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (2053141427631101057909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082F02LogValue.lo = N3.frac (1526624474185) (549755813888) := by simp only [q11EdgeS005G004082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082F02LogValue.hi = N3.frac (763312237093) (274877906944) := by simp only [q11EdgeS005G004082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1526624474185 : Int) * (1099511627776 : Int) = (1526624474185 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) = N3.frac (1526624474185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (763312237093 : Int) * (549755813888 : Int) = (763312237093 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) = N3.frac (763312237093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082F02AtanValue.lo = N3.frac (1413439766779) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082F02AtanValue.hi = N3.frac (1413439766781) (1099511627776) := by simp only [q11EdgeS005G004082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1526624474185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (427112846409 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (427112846409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2053141427631101057909 : Int) * (427112846409 : Int) * (586863478607849360722053038080000 : Int) = (876923079235757454858244131698781 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (876923079235757454858244131698781) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (1413439766779 : Int) * (3667896741299058504512831488 : Int) = (5319351570324125485325078125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.lo) = N3.frac (5319351570324125485325078125) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((876923079235757454858244131698781 : Int) * 3667896741299058504512831488 + (5319351570324125485325078125 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (1728019330487617532510256631698781 : Int) * 586863478607849360722053038080000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.lo)) = N3.frac (1728019330487617532510256631698781) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((763312237093 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (213556423205 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (213556423205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2053141427631101057909 : Int) * (213556423205 : Int) * (58686347860784936072205303808000 : Int) = (87692307923781059628587523275669 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (87692307923781059628587523275669) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (1413439766781 : Int) * (3667896741299058504512831488 : Int) = (5319351570331652302803046875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.hi) = N3.frac (5319351570331652302803046875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((87692307923781059628587523275669 : Int) * 3667896741299058504512831488 + (5319351570331652302803046875 : Int) * 58686347860784936072205303808000) * (58686347860784936072205303808000 : Int) = (172801933049087496473436273275669 : Int) * 58686347860784936072205303808000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.hi)) = N3.frac (172801933049087496473436273275669) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt79 : (3237511646490 : Int) * 586863478607849360722053038080000 ≤ (1728019330487617532510256631698781 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1728019330487617532510256631698781 : Int) * 1099511627776 < ((3237511646490 : Int)+1) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.lo))) = N3.frac (3237511646490) 1099511627776 := root129_rdn_cert (3237511646490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58686347860784936072205303808000 : Nat) := by decide +kernel
  have hInt83 : ((3237511646497 : Int)-1) * 58686347860784936072205303808000 < (172801933049087496473436273275669 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (172801933049087496473436273275669 : Int) * 1099511627776 ≤ (3237511646497 : Int) * 58686347860784936072205303808000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.hi))) = N3.frac (3237511646497) 1099511627776 := root129_rup_cert (3237511646497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082F02.g.lo = N3.frac (1618755823245) (549755813888) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3237511646490 : Int) * 549755813888 = (1618755823245 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.lo))) = q11EdgeS005G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082F02.g.hi = N3.frac (3237511646497) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3237511646497 : Int) * 1099511627776 = (3237511646497 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F02AtanValue.hi))) = q11EdgeS005G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082F02.l.lo = N3.frac (1526624474185) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1526624474185 : Int) * 1099511627776 = (1526624474185 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.lo) = q11EdgeS005G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082F02.l.hi = N3.frac (763312237093) (549755813888) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (763312237093 : Int) * 549755813888 = (763312237093 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F02LogValue.hi) = q11EdgeS005G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082F02.a.lo = N3.frac (1413439766779) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1413439766779 : Int) * 1099511627776 = (1413439766779 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082F02AtanValue.lo = q11EdgeS005G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082F02.a.hi = N3.frac (1413439766781) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1413439766781 : Int) * 1099511627776 = (1413439766781 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082F02AtanValue.hi = q11EdgeS005G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082F02_exact : edge (q11EdgeS005G004082X + frequencyEdge 2) q11EdgeS005G004082Y = q11EdgeS005G004082F02 := by
  rw [q11EdgeS005G004082F02U_exact]
  exact q11EdgeS005G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
