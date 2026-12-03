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

def q11EdgeS005G004082F03U : Rat := ((2586890652088970262909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082F03LogArgument : Rat := ((7054582326483895254964870811018096581142281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082F03AtanArgument : Rat := ((2586890652088970262909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082F03U_exact : q11EdgeS005G004082X + frequencyEdge 3 = q11EdgeS005G004082F03U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 2 + (7 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (2586890652088970262909 : Int) * 533749224457869205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X + frequencyEdge 3) = N3.frac (2586890652088970262909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082F03U = N3.frac (2586890652088970262909) (533749224457869205000) := by simp only [q11EdgeS005G004082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2586890652088970262909 : Int) * 533749224457869205000 = (2586890652088970262909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X + frequencyEdge 3) = q11EdgeS005G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082F03LogArgument_exact : q11EdgeS005G004082F03U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082F03LogArgument := by
  have hBridge1 : q11EdgeS005G004082F03U = N3.frac (2586890652088970262909) (533749224457869205000) := by simp only [q11EdgeS005G004082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2586890652088970262909 : Int) * (2586890652088970262909 : Int) * (284888234609376841934138048887332025000000 : Int) = (6692003245865297786858464561018096581142281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03U * q11EdgeS005G004082F03U) = N3.frac (6692003245865297786858464561018096581142281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03U ^ 2) = (q11EdgeS005G004082F03U * q11EdgeS005G004082F03U) := pow_two q11EdgeS005G004082F03U
  have hBridge8 : (q11EdgeS005G004082F03U ^ 2) = N3.frac (6692003245865297786858464561018096581142281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6692003245865297786858464561018096581142281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082F03U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082F03LogArgument = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 = (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082F03U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082F03AtanArgument_exact : q11EdgeS005G004082F03U / q11EdgeS005G004082Y = q11EdgeS005G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G004082F03U = N3.frac (2586890652088970262909) (533749224457869205000) := by simp only [q11EdgeS005G004082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2586890652088970262909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (2586890652088970262909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03U / q11EdgeS005G004082Y) = N3.frac (2586890652088970262909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082F03AtanArgument = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2586890652088970262909 : Int) * 602145398237500000000 = (2586890652088970262909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F03U / q11EdgeS005G004082Y) = q11EdgeS005G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082F03LogK : Int := 5
def q11EdgeS005G004082F03LogDown : Rat := ((850837534115 : Rat) / 1099511627776)
def q11EdgeS005G004082F03LogUp : Rat := ((212709383529 : Rat) / 274877906944)
def q11EdgeS005G004082F03LogY : Rat := ((-248674093661 : Rat) / 1950349161891)
theorem q11EdgeS005G004082F03LogK_exact : logRed q11EdgeS005G004082F03LogArgument = q11EdgeS005G004082F03LogK := by
  have hBridge1 : q11EdgeS005G004082F03LogArgument = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (139886582716947918032527148700645821864121 : Int) * 7054582326483895254964870811018096581142281 + (-3463959877108688758011982445440881701452598 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082F03LogArgument.num = (7054582326483895254964870811018096581142281 : Int) ∧ q11EdgeS005G004082F03LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (139886582716947918032527148700645821864121) (-3463959877108688758011982445440881701452598) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7054582326483895254964870811018096581142281 := by decide +kernel
  have hInt6 : (7054582326483895254964870811018096581142281 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7054582326483895254964870811018096581142281 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9116423507500058941892417564394624800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7054582326483895254964870811018096581142281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F03LogArgument / pow2z (5 : Int)) = N3.frac (7054582326483895254964870811018096581142281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9116423507500058941892417564394624800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7054582326483895254964870811018096581142281 : Int) * 3 ≤ (4 : Int) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (9116423507500058941892417564394624800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 9116423507500058941892417564394624800000000 ≤ (7054582326483895254964870811018096581142281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7054582326483895254964870811018096581142281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G004082F03LogDown_exact : rdn (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK) = q11EdgeS005G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogArgument = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9116423507500058941892417564394624800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7054582326483895254964870811018096581142281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK) = N3.frac (7054582326483895254964870811018096581142281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9116423507500058941892417564394624800000000 : Nat) := by decide +kernel
  have hInt17 : (850837534115 : Int) * 9116423507500058941892417564394624800000000 ≤ (7054582326483895254964870811018096581142281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7054582326483895254964870811018096581142281 : Int) * 1099511627776 < ((850837534115 : Int)+1) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK)) = N3.frac (850837534115) 1099511627776 := root129_rdn_cert (850837534115 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F03LogDown = N3.frac (850837534115) (1099511627776) := by simp only [q11EdgeS005G004082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (850837534115 : Int) * 1099511627776 = (850837534115 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK)) = q11EdgeS005G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F03LogUp_exact : rup (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK) = q11EdgeS005G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogArgument = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9116423507500058941892417564394624800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7054582326483895254964870811018096581142281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (7054582326483895254964870811018096581142281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK) = N3.frac (7054582326483895254964870811018096581142281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9116423507500058941892417564394624800000000 : Nat) := by decide +kernel
  have hInt17 : ((850837534116 : Int)-1) * 9116423507500058941892417564394624800000000 < (7054582326483895254964870811018096581142281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7054582326483895254964870811018096581142281 : Int) * 1099511627776 ≤ (850837534116 : Int) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK)) = N3.frac (850837534116) 1099511627776 := root129_rup_cert (850837534116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F03LogUp = N3.frac (212709383529) (274877906944) := by simp only [q11EdgeS005G004082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (850837534116 : Int) * 274877906944 = (212709383529 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082F03LogArgument / pow2z q11EdgeS005G004082F03LogK)) = q11EdgeS005G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F03LogY_exact : logCoordinate q11EdgeS005G004082F03LogDown = q11EdgeS005G004082F03LogY := by
  have hBridge1 : q11EdgeS005G004082F03LogDown = N3.frac (850837534115) (1099511627776) := by simp only [q11EdgeS005G004082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((850837534115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-248674093661 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082F03LogDown - (1 : Rat)) = N3.frac (-248674093661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((850837534115 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1950349161891 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F03LogDown + (1 : Rat)) = N3.frac (1950349161891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-248674093661 : Int) * 1099511627776 * (1950349161891 : Int) = (-248674093661 : Int) * 1099511627776 * (1950349161891 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082F03LogDown - (1 : Rat)) / (q11EdgeS005G004082F03LogDown + (1 : Rat))) = N3.frac (-248674093661) (1950349161891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082F03LogDown = ((q11EdgeS005G004082F03LogDown - (1 : Rat)) / (q11EdgeS005G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082F03LogDown = N3.frac (-248674093661) (1950349161891) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-248674093661 : Int) * 1950349161891 = (-248674093661 : Int) * 1950349161891 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082F03LogDown = q11EdgeS005G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082F03LogH0 : Rat := ((14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132 : Rat) / 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685)
def q11EdgeS005G004082F03LogH1 : Rat := ((1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007 : Rat) / 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885)
def q11EdgeS005G004082F03LogH2 : Rat := ((204184839438277043507962204060753741277552920234030575383810936626867605472 : Rat) / 1009056868612008746571272659505049362188211597323366484418685082091728852085)
def q11EdgeS005G004082F03LogH3 : Rat := ((53734091560294793989110339040599932225709203881037 : Rat) / 371380368305271036312382618835523403839428734064799)
def q11EdgeS005G004082F03LogH4 : Rat := ((1570334430737083911003740 : Rat) / 13947493462059395797884897)
def q11EdgeS005G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F03LogP1 : Rat := ((61838804858119800382921 : Rat) / 3803861853288926126695881)
def q11EdgeS005G004082F03LogP2 : Rat := ((3824037786280621025166745142192184018228492241 : Rat) / 14469364998906663752430491642942470279458262366161)
def q11EdgeS005G004082F03LogP3 : Rat := ((236473926435883754393439051318218589481967886785523176592544277415961 : Rat) / 55039465560655022540251235973002692482993359854001808241019186295912482841)
def q11EdgeS005G004082F03LogP4 : Rat := ((14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081 : Rat) / 209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921)
def q11EdgeS005G004082F03LogP5 : Rat := ((904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601 : Rat) / 796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401)
def q11EdgeS005G004082F03LogP6 : Rat := ((55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521 : Rat) / 3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281)
theorem q11EdgeS005G004082F03LogH6_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 6 0 = q11EdgeS005G004082F03LogH6 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082F03LogH5_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 5 1 = q11EdgeS005G004082F03LogH5 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3803861853288926126695881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH6)) = q11EdgeS005G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 5 0 q11EdgeS005G004082F03LogH6 q11EdgeS005G004082F03LogH5 q11EdgeS005G004082F03LogH6_exact hBridge32
theorem q11EdgeS005G004082F03LogH4_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 4 2 = q11EdgeS005G004082F03LogH4 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH4 = N3.frac (1570334430737083911003740) (13947493462059395797884897) := by simp only [q11EdgeS005G004082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41842480386178187393654691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (1 : Int) * (41842480386178187393654691 : Int) = (61838804858119800382921 : Int) * 3803861853288926126695881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH5) = N3.frac (61838804858119800382921) (41842480386178187393654691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41842480386178187393654691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13947493462059395797884897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41842480386178187393654691 + (61838804858119800382921 : Int) * 9) * (13947493462059395797884897 : Int) = (1570334430737083911003740 : Int) * 9 * 41842480386178187393654691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH5)) = N3.frac (1570334430737083911003740) (13947493462059395797884897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13947493462059395797884897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13947493462059395797884897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1570334430737083911003740 : Int) * 13947493462059395797884897 = (1570334430737083911003740 : Int) * 13947493462059395797884897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH5)) = q11EdgeS005G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 4 1 q11EdgeS005G004082F03LogH5 q11EdgeS005G004082F03LogH4 q11EdgeS005G004082F03LogH5_exact hBridge32
theorem q11EdgeS005G004082F03LogH3_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 3 3 = q11EdgeS005G004082F03LogH3 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH3 = N3.frac (53734091560294793989110339040599932225709203881037) (371380368305271036312382618835523403839428734064799) := by simp only [q11EdgeS005G004082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH4 = N3.frac (1570334430737083911003740) (13947493462059395797884897) := by simp only [q11EdgeS005G004082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13947493462059395797884897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53054338329324433758911802690789057691346962009257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (1570334430737083911003740 : Int) * (53054338329324433758911802690789057691346962009257 : Int) = (97107604424337175742648049972982076337463124540 : Int) * 3803861853288926126695881 * 13947493462059395797884897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH4) = N3.frac (97107604424337175742648049972982076337463124540) (53054338329324433758911802690789057691346962009257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53054338329324433758911802690789057691346962009257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (371380368305271036312382618835523403839428734064799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53054338329324433758911802690789057691346962009257 + (97107604424337175742648049972982076337463124540 : Int) * 7) * (371380368305271036312382618835523403839428734064799 : Int) = (53734091560294793989110339040599932225709203881037 : Int) * 7 * 53054338329324433758911802690789057691346962009257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH4)) = N3.frac (53734091560294793989110339040599932225709203881037) (371380368305271036312382618835523403839428734064799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371380368305271036312382618835523403839428734064799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (371380368305271036312382618835523403839428734064799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53734091560294793989110339040599932225709203881037 : Int) * 371380368305271036312382618835523403839428734064799 = (53734091560294793989110339040599932225709203881037 : Int) * 371380368305271036312382618835523403839428734064799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH4)) = q11EdgeS005G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 3 2 q11EdgeS005G004082F03LogH4 q11EdgeS005G004082F03LogH3 q11EdgeS005G004082F03LogH4_exact hBridge32
theorem q11EdgeS005G004082F03LogH2_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 2 4 = q11EdgeS005G004082F03LogH2 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH2 = N3.frac (204184839438277043507962204060753741277552920234030575383810936626867605472) (1009056868612008746571272659505049362188211597323366484418685082091728852085) := by simp only [q11EdgeS005G004082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH3 = N3.frac (53734091560294793989110339040599932225709203881037) (371380368305271036312382618835523403839428734064799) := by simp only [q11EdgeS005G004082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (371380368305271036312382618835523403839428734064799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201811373722401749314254531901009872437642319464673296883737016418345770417 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (53734091560294793989110339040599932225709203881037 : Int) * (201811373722401749314254531901009872437642319464673296883737016418345770417 : Int) = (474693143175058838741534431948773767982120153871455700014784041704367011 : Int) * 3803861853288926126695881 * 371380368305271036312382618835523403839428734064799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH3) = N3.frac (474693143175058838741534431948773767982120153871455700014784041704367011) (201811373722401749314254531901009872437642319464673296883737016418345770417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201811373722401749314254531901009872437642319464673296883737016418345770417 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1009056868612008746571272659505049362188211597323366484418685082091728852085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 201811373722401749314254531901009872437642319464673296883737016418345770417 + (474693143175058838741534431948773767982120153871455700014784041704367011 : Int) * 5) * (1009056868612008746571272659505049362188211597323366484418685082091728852085 : Int) = (204184839438277043507962204060753741277552920234030575383810936626867605472 : Int) * 5 * 201811373722401749314254531901009872437642319464673296883737016418345770417 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH3)) = N3.frac (204184839438277043507962204060753741277552920234030575383810936626867605472) (1009056868612008746571272659505049362188211597323366484418685082091728852085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1009056868612008746571272659505049362188211597323366484418685082091728852085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1009056868612008746571272659505049362188211597323366484418685082091728852085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204184839438277043507962204060753741277552920234030575383810936626867605472 : Int) * 1009056868612008746571272659505049362188211597323366484418685082091728852085 = (204184839438277043507962204060753741277552920234030575383810936626867605472 : Int) * 1009056868612008746571272659505049362188211597323366484418685082091728852085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH3)) = q11EdgeS005G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 2 3 q11EdgeS005G004082F03LogH3 q11EdgeS005G004082F03LogH2 q11EdgeS005G004082F03LogH3_exact hBridge32
theorem q11EdgeS005G004082F03LogH1_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 1 5 = q11EdgeS005G004082F03LogH1 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH1 = N3.frac (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007) (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885) := by simp only [q11EdgeS005G004082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH2 = N3.frac (204184839438277043507962204060753741277552920234030575383810936626867605472) (1009056868612008746571272659505049362188211597323366484418685082091728852085) := by simp only [q11EdgeS005G004082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1009056868612008746571272659505049362188211597323366484418685082091728852085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (204184839438277043507962204060753741277552920234030575383810936626867605472 : Int) * (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) = (12626546441010137851181418998509263432414888089473190645550821594301273121336907386208315954943712 : Int) * 3803861853288926126695881 * 1009056868612008746571272659505049362188211597323366484418685082091728852085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH2) = N3.frac (12626546441010137851181418998509263432414888089473190645550821594301273121336907386208315954943712) (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 + (12626546441010137851181418998509263432414888089473190645550821594301273121336907386208315954943712 : Int) * 3) * (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) = (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007 : Int) * 3 * 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH2)) = N3.frac (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007) (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007 : Int) * 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 = (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007 : Int) * 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH2)) = q11EdgeS005G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 1 4 q11EdgeS005G004082F03LogH2 q11EdgeS005G004082F03LogH1 q11EdgeS005G004082F03LogH2_exact hBridge32
theorem q11EdgeS005G004082F03LogH0_exact : hsum (q11EdgeS005G004082F03LogY ^ 2) 0 6 = q11EdgeS005G004082F03LogH0 := by
  have hBridge1 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge8 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F03LogH0 = N3.frac (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132) (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685) := by simp only [q11EdgeS005G004082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F03LogH1 = N3.frac (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007) (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885) := by simp only [q11EdgeS005G004082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61838804858119800382921 : Int) * (1292064189878475478334098353053396590326746048281271454149138217050038760652045307716681795297531007 : Int) * (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) = (79899705302059693623946467996608313825165291698869011690346472507147208593942748477010454386191421746333385957764470731447 : Int) * 3803861853288926126695881 * 3838312930312396021448750802164661980682993480575394790510762186367212462592125200991420438027761885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH1) = N3.frac (79899705302059693623946467996608313825165291698869011690346472507147208593942748477010454386191421746333385957764470731447) (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 + (79899705302059693623946467996608313825165291698869011690346472507147208593942748477010454386191421746333385957764470731447 : Int) * 1) * (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) = (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132 : Int) * 1 * 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH1)) = N3.frac (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132) (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132 : Int) * 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 = (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132 : Int) * 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F03LogY ^ 2) * q11EdgeS005G004082F03LogH1)) = q11EdgeS005G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 0 5 q11EdgeS005G004082F03LogH1 q11EdgeS005G004082F03LogH0 q11EdgeS005G004082F03LogH1_exact hBridge32
theorem q11EdgeS005G004082F03LogP0_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F03LogP0 := by
  have hBridge1 : q11EdgeS005G004082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082F03LogP1_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F03LogP1 := by
  have hBridge1 : q11EdgeS005G004082F03LogP1 = N3.frac (61838804858119800382921) (3803861853288926126695881) := by simp only [q11EdgeS005G004082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61838804858119800382921 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP0 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61838804858119800382921 : Int) * 3803861853288926126695881 = (61838804858119800382921 : Int) * 3803861853288926126695881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP0 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 0 q11EdgeS005G004082F03LogP0 q11EdgeS005G004082F03LogP1 q11EdgeS005G004082F03LogP0_exact hBridge19
theorem q11EdgeS005G004082F03LogP2_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F03LogP2 := by
  have hBridge1 : q11EdgeS005G004082F03LogP2 = N3.frac (3824037786280621025166745142192184018228492241) (14469364998906663752430491642942470279458262366161) := by simp only [q11EdgeS005G004082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP1 = N3.frac (61838804858119800382921) (3803861853288926126695881) := by simp only [q11EdgeS005G004082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14469364998906663752430491642942470279458262366161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61838804858119800382921 : Int) * (61838804858119800382921 : Int) * (14469364998906663752430491642942470279458262366161 : Int) = (3824037786280621025166745142192184018228492241 : Int) * 3803861853288926126695881 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP1 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (3824037786280621025166745142192184018228492241) (14469364998906663752430491642942470279458262366161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14469364998906663752430491642942470279458262366161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14469364998906663752430491642942470279458262366161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3824037786280621025166745142192184018228492241 : Int) * 14469364998906663752430491642942470279458262366161 = (3824037786280621025166745142192184018228492241 : Int) * 14469364998906663752430491642942470279458262366161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP1 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 1 q11EdgeS005G004082F03LogP1 q11EdgeS005G004082F03LogP2 q11EdgeS005G004082F03LogP1_exact hBridge19
theorem q11EdgeS005G004082F03LogP3_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F03LogP3 := by
  have hBridge1 : q11EdgeS005G004082F03LogP3 = N3.frac (236473926435883754393439051318218589481967886785523176592544277415961) (55039465560655022540251235973002692482993359854001808241019186295912482841) := by simp only [q11EdgeS005G004082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP2 = N3.frac (3824037786280621025166745142192184018228492241) (14469364998906663752430491642942470279458262366161) := by simp only [q11EdgeS005G004082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (14469364998906663752430491642942470279458262366161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55039465560655022540251235973002692482993359854001808241019186295912482841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3824037786280621025166745142192184018228492241 : Int) * (61838804858119800382921 : Int) * (55039465560655022540251235973002692482993359854001808241019186295912482841 : Int) = (236473926435883754393439051318218589481967886785523176592544277415961 : Int) * 14469364998906663752430491642942470279458262366161 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP2 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (236473926435883754393439051318218589481967886785523176592544277415961) (55039465560655022540251235973002692482993359854001808241019186295912482841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55039465560655022540251235973002692482993359854001808241019186295912482841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55039465560655022540251235973002692482993359854001808241019186295912482841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (236473926435883754393439051318218589481967886785523176592544277415961 : Int) * 55039465560655022540251235973002692482993359854001808241019186295912482841 = (236473926435883754393439051318218589481967886785523176592544277415961 : Int) * 55039465560655022540251235973002692482993359854001808241019186295912482841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP2 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 2 q11EdgeS005G004082F03LogP2 q11EdgeS005G004082F03LogP3 q11EdgeS005G004082F03LogP2_exact hBridge19
theorem q11EdgeS005G004082F03LogP4_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F03LogP4 := by
  have hBridge1 : q11EdgeS005G004082F03LogP4 = N3.frac (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081) (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921) := by simp only [q11EdgeS005G004082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP3 = N3.frac (236473926435883754393439051318218589481967886785523176592544277415961) (55039465560655022540251235973002692482993359854001808241019186295912482841) := by simp only [q11EdgeS005G004082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (55039465560655022540251235973002692482993359854001808241019186295912482841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (236473926435883754393439051318218589481967886785523176592544277415961 : Int) * (61838804858119800382921 : Int) * (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 : Int) = (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081 : Int) * 55039465560655022540251235973002692482993359854001808241019186295912482841 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP3 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081) (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081 : Int) * 209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 = (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081 : Int) * 209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP3 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 3 q11EdgeS005G004082F03LogP3 q11EdgeS005G004082F03LogP4 q11EdgeS005G004082F03LogP3_exact hBridge19
theorem q11EdgeS005G004082F03LogP5_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F03LogP5 := by
  have hBridge1 : q11EdgeS005G004082F03LogP5 = N3.frac (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601) (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401) := by simp only [q11EdgeS005G004082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP4 = N3.frac (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081) (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921) := by simp only [q11EdgeS005G004082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14623264990901992603646128908515344129601421017596124872604149801205335881966617380197202081 : Int) * (61838804858119800382921 : Int) * (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 : Int) = (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601 : Int) * 209362523471585237533568225572617926219072371667748806755132482892757043414115920054077478437877921 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP4 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601) (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601 : Int) * 796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 = (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601 : Int) * 796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP4 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 4 q11EdgeS005G004082F03LogP4 q11EdgeS005G004082F03LogP5 q11EdgeS005G004082F03LogP4_exact hBridge19
theorem q11EdgeS005G004082F03LogP6_exact : (q11EdgeS005G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F03LogP6 := by
  have hBridge1 : q11EdgeS005G004082F03LogP6 = N3.frac (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521) (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281) := by simp only [q11EdgeS005G004082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F03LogP5 = N3.frac (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601) (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401) := by simp only [q11EdgeS005G004082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge10 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge9.trans hBridge8
  have hInt11 : (796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (904285230160963338765697617155891616153157601630956889942981883076399968281917018710373995065237228149796618058601 : Int) * (61838804858119800382921 : Int) * (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 : Int) = (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521 : Int) * 796386116541870517473804576183874279940185535113517019176966286582341373732554343354452007960482570874903702148292971543401 * 3803861853288926126695881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F03LogP5 * (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521) (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521 : Int) * 3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 = (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521 : Int) * 3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F03LogP5 * (q11EdgeS005G004082F03LogY ^ 2)) = q11EdgeS005G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03LogY ^ 2) 5 q11EdgeS005G004082F03LogP5 q11EdgeS005G004082F03LogP6 q11EdgeS005G004082F03LogP5_exact hBridge19
def q11EdgeS005G004082F03LogPositive : QI := ⟨((882175484283 : Rat) / 274877906944), ((3528701937145 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F03LogPositive_exact : logPos q11EdgeS005G004082F03LogArgument q11EdgeS005G004082F03LogK = q11EdgeS005G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082F03LogArgument q11EdgeS005G004082F03LogK q11EdgeS005G004082F03LogDown q11EdgeS005G004082F03LogUp q11EdgeS005G004082F03LogY q11EdgeS005G004082F03LogH0 q11EdgeS005G004082F03LogP6 q11EdgeS005G004082F03LogPositive
    q11EdgeS005G004082F03LogDown_exact q11EdgeS005G004082F03LogUp_exact q11EdgeS005G004082F03LogY_exact q11EdgeS005G004082F03LogH0_exact q11EdgeS005G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03LogDown = N3.frac (850837534115) (1099511627776) := by simp only [q11EdgeS005G004082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F03LogUp = N3.frac (212709383529) (274877906944) := by simp only [q11EdgeS005G004082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F03LogY = N3.frac (-248674093661) (1950349161891) := by simp only [q11EdgeS005G004082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082F03LogH0 = N3.frac (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132) (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685) := by simp only [q11EdgeS005G004082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F03LogP6 = N3.frac (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521) (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281) := by simp only [q11EdgeS005G004082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (850837534115 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1950349161891 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-248674093661 : Int) * 1 < (0 : Int) * 1950349161891 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082F03LogY) = N3.frac (248674093661) (1950349161891) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-248674093661) (1950349161891))
  have hInt18 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-248674093661 : Int) * (14680311841903019180643697031367636779395233435446681029934728393183405727024105709975297266995038554452901258676468949027132 : Int) * (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) = (-3650613241946078816206070193847623363403558674263226755809580593163086269712956262127161974569041541512326816213297028327131257798210252 : Int) * 1950349161891 * 14600412136600959487019750563371028465570068143747812018244381920676258518430162961498286812608847132706567872718704478295685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0) = N3.frac (-3650613241946078816206070193847623363403558674263226755809580593163086269712956262127161974569041541512326816213297028327131257798210252) (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3650613241946078816206070193847623363403558674263226755809580593163086269712956262127161974569041541512326816213297028327131257798210252 : Int) * (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) = (-7301226483892157632412140387695246726807117348526453511619161186326172539425912524254323949138083083024653632426594056654262515596420504 : Int) * 1 * 28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) = N3.frac (-7301226483892157632412140387695246726807117348526453511619161186326172539425912524254323949138083083024653632426594056654262515596420504) (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5908276130994716006686723983350880891026037860283551005794976193695420628670124284206974235896600034399021750056173875263856415887762571112107577458176918512371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (248674093661 : Int) * (55919917884003761552067209557989147834328326642342367478653290023733682827191974415878278214358509457236033440822236322675349183417553521 : Int) * (5908276130994716006686723983350880891026037860283551005794976193695420628670124284206974235896600034399021750056173875263856415887762571112107577458176918512371 : Int) = (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 1950349161891 * 3029342769202530294690792286695266747460382140414267350094173206743832009401607840530735434804391295343197835695320712709720626717772353125119431281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) = N3.frac (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381) (5908276130994716006686723983350880891026037860283551005794976193695420628670124284206974235896600034399021750056173875263856415887762571112107577458176918512371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1950349161891 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-248674093661 : Int) * (-248674093661 : Int) * (3803861853288926126695881 : Int) = (61838804858119800382921 : Int) * 1950349161891 * 1950349161891 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) = N3.frac (61838804858119800382921) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082F03LogY ^ 2) = (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogY) := pow_two q11EdgeS005G004082F03LogY
  have hBridge39 : (q11EdgeS005G004082F03LogY ^ 2) = N3.frac (61838804858119800382921) (3803861853288926126695881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3803861853288926126695881 - (61838804858119800382921 : Int) * 1) * (3803861853288926126695881 : Int) = (3742023048430806326312960 : Int) * 1 * 3803861853288926126695881 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2)) = N3.frac (3742023048430806326312960) (3803861853288926126695881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5908276130994716006686723983350880891026037860283551005794976193695420628670124284206974235896600034399021750056173875263856415887762571112107577458176918512371 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3803861853288926126695881 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5812226182599095877221880417338604880576460734987165674467559772456952530692141877764458368321039519307572057751215541314495962603219563650356153887405490831360 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3742023048430806326312960 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 3803861853288926126695881 * (5812226182599095877221880417338604880576460734987165674467559772456952530692141877764458368321039519307572057751215541314495962603219563650356153887405490831360 : Int) = (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 5908276130994716006686723983350880891026037860283551005794976193695420628670124284206974235896600034399021750056173875263856415887762571112107577458176918512371 * (3742023048430806326312960 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))) = N3.frac (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381) (5812226182599095877221880417338604880576460734987165674467559772456952530692141877764458368321039519307572057751215541314495962603219563650356153887405490831360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5812226182599095877221880417338604880576460734987165674467559772456952530692141877764458368321039519307572057751215541314495962603219563650356153887405490831360 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * (2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 : Int) = (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 1 * 5812226182599095877221880417338604880576460734987165674467559772456952530692141877764458368321039519307572057751215541314495962603219563650356153887405490831360 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2)))) = N3.frac (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381) (2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G004082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((212709383529 : Int) * 1099511627776 - (850837534115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (850837534115 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (850837534115 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (850837534115 : Int) = (1 : Int) * 1099511627776 * (850837534115 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) / q11EdgeS005G004082F03LogDown) = N3.frac (1) (850837534115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7301226483892157632412140387695246726807117348526453511619161186326172539425912524254323949138083083024653632426594056654262515596420504 : Int) * 2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 - (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335) * (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) = (-8196407335514324933683367468472173158761003647672841382526476329188420631587314974844089361471701359429712774241839826778034471412466072456835363783988197113743 : Int) * 28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 * 2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) = N3.frac (-8196407335514324933683367468472173158761003647672841382526476329188420631587314974844089361471701359429712774241839826778034471412466072456835363783988197113743) (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8196407335514324933683367468472173158761003647672841382526476329188420631587314974844089361471701359429712774241839826778034471412466072456835363783988197113743 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) * (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Int) = (1956817968821148817692746468473977193584496241511687085166444970890701534010422987858882513141625474677802988447105188361171333857256991419454426871803657436445852259865615341 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogK : Rat) * L2.lo)) = N3.frac (1956817968821148817692746468473977193584496241511687085166444970890701534010422987858882513141625474677802988447105188361171333857256991419454426871803657436445852259865615341) (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7301226483892157632412140387695246726807117348526453511619161186326172539425912524254323949138083083024653632426594056654262515596420504 : Int) * 2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 + (13905834897402180333875071997790307759375337610483247538815108661507746756289604323521630722252803815801067654047156896156446000933056572352634330381 : Int) * 28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335) * (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) = (-8196407335208396565940519501126921574809616876966583955095844883334488241034144546205718066354225483540151090294216338388997019697024260436308119192230241845361 : Int) * 28475901573882865941015415804634560451495286153694303281447947480210253645361917708972734186604002776485993104988032042843297639831740335 * 2906113091299547938610940208669302440288230367493582837233779886228476265346070938882229184160519759653786028875607770657247981301609781825178076943702745415680 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) = N3.frac (-8196407335208396565940519501126921574809616876966583955095844883334488241034144546205718066354225483540151090294216338388997019697024260436308119192230241845361) (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (850837534115 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8196407335208396565940519501126921574809616876966583955095844883334488241034144546205718066354225483540151090294216338388997019697024260436308119192230241845361 : Int) * 850837534115 + (1 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) * (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) = (-8196407335170825064070252568815447355009221010126364128409397678314228579838728385966912802386825197612573893782666733057641855405313683525192452243646075191409 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 * 850837534115 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) / q11EdgeS005G004082F03LogDown)) = N3.frac (-8196407335170825064070252568815447355009221010126364128409397678314228579838728385966912802386825197612573893782666733057641855405313683525192452243646075191409) (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8196407335170825064070252568815447355009221010126364128409397678314228579838728385966912802386825197612573893782666733057641855405313683525192452243646075191409 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480) * (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Int) = (1956817968827700557762573569603093269870342653198074888975285366266646417505685982293615765737124705319276023984596065140753373644460032807351757165686612223179838050726814739 : Int) * 31967244004295027324720342295362326843170534042429411209571578748513238918806780327704521025765717356191646317631685477229727794317707600076958846380730199572480 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) / q11EdgeS005G004082F03LogDown)) + ((q11EdgeS005G004082F03LogK : Rat) * L2.hi)) = N3.frac (1956817968827700557762573569603093269870342653198074888975285366266646417505685982293615765737124705319276023984596065140753373644460032807351757165686612223179838050726814739) (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3528701937132 : Int) * 609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 ≤ (1956817968821148817692746468473977193584496241511687085166444970890701534010422987858882513141625474677802988447105188361171333857256991419454426871803657436445852259865615341 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1956817968821148817692746468473977193584496241511687085166444970890701534010422987858882513141625474677802988447105188361171333857256991419454426871803657436445852259865615341 : Int) * 1099511627776 < ((3528701937132 : Int)+1) * 609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogK : Rat) * L2.lo))) = N3.frac (3528701937132) 1099511627776 := root129_rdn_cert (3528701937132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3528701937145 : Int)-1) * 609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 < (1956817968827700557762573569603093269870342653198074888975285366266646417505685982293615765737124705319276023984596065140753373644460032807351757165686612223179838050726814739 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1956817968827700557762573569603093269870342653198074888975285366266646417505685982293615765737124705319276023984596065140753373644460032807351757165686612223179838050726814739 : Int) * 1099511627776 ≤ (3528701937145 : Int) * 609726791463757082456976743609663521636400872086132263366157126398339060188422781519022388949694010852654386856683454079241329084734107972659279754271129600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) / q11EdgeS005G004082F03LogDown)) + ((q11EdgeS005G004082F03LogK : Rat) * L2.hi))) = N3.frac (3528701937145) 1099511627776 := root129_rup_cert (3528701937145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082F03LogPositive.lo = N3.frac (882175484283) (274877906944) := by simp only [q11EdgeS005G004082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082F03LogPositive.hi = N3.frac (3528701937145) (1099511627776) := by simp only [q11EdgeS005G004082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3528701937132 : Int) * 274877906944 = (882175484283 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogK : Rat) * L2.lo))) = q11EdgeS005G004082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3528701937145 : Int) * 1099511627776 = (3528701937145 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082F03LogY * q11EdgeS005G004082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082F03LogY) * q11EdgeS005G004082F03LogP6) / ((1 : Rat) - (q11EdgeS005G004082F03LogY ^ 2))))) + ((q11EdgeS005G004082F03LogUp - q11EdgeS005G004082F03LogDown) / q11EdgeS005G004082F03LogDown)) + ((q11EdgeS005G004082F03LogK : Rat) * L2.hi))) = q11EdgeS005G004082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082F03LogValue : QI := ⟨((882175484283 : Rat) / 274877906944), ((3528701937145 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F03LogValue_exact : logI q11EdgeS005G004082F03LogArgument = q11EdgeS005G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082F03LogArgument q11EdgeS005G004082F03LogK q11EdgeS005G004082F03LogPositive q11EdgeS005G004082F03LogValue q11EdgeS005G004082F03LogK_exact q11EdgeS005G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03LogArgument = N3.frac (7054582326483895254964870811018096581142281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (7054582326483895254964870811018096581142281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F03LogPositive.lo = N3.frac (882175484283) (274877906944) := by simp only [q11EdgeS005G004082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082F03LogPositive.hi = N3.frac (3528701937145) (1099511627776) := by simp only [q11EdgeS005G004082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082F03LogValue.lo = N3.frac (882175484283) (274877906944) := by simp only [q11EdgeS005G004082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082F03LogValue.hi = N3.frac (3528701937145) (1099511627776) := by simp only [q11EdgeS005G004082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (882175484283 : Int) * 274877906944 = (882175484283 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F03LogPositive.lo = q11EdgeS005G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3528701937145 : Int) * 1099511627776 = (3528701937145 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082F03LogPositive.hi = q11EdgeS005G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082F03AtanMagnitude : Rat := ((2586890652088970262909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082F03AtanReduced : Rat := ((602145398237500000000 : Rat) / 2586890652088970262909)
def q11EdgeS005G004082F03AtanRatio : Rat := ((-178309059138970262909 : Rat) / 10949708006593381051636)
def q11EdgeS005G004082F03AtanDown : Rat := ((-2238106301 : Rat) / 137438953472)
def q11EdgeS005G004082F03AtanUp : Rat := ((-17904850407 : Rat) / 1099511627776)
def q11EdgeS005G004082F03AtanIndex : Nat := 1
theorem q11EdgeS005G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082F03AtanArgument = q11EdgeS005G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082F03AtanArgument = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (2586890652088970262909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082F03AtanMagnitude = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2586890652088970262909 : Int) * 602145398237500000000 = (2586890652088970262909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F03AtanArgument = q11EdgeS005G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082F03AtanMagnitude = q11EdgeS005G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G004082F03AtanMagnitude = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (2586890652088970262909 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (2586890652088970262909 : Int) = (602145398237500000000 : Int) * 1 * (2586890652088970262909 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082F03AtanMagnitude) = N3.frac (602145398237500000000) (2586890652088970262909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082F03AtanReduced = N3.frac (602145398237500000000) (2586890652088970262909) := by simp only [q11EdgeS005G004082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 2586890652088970262909 = (602145398237500000000 : Int) * 2586890652088970262909 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082F03AtanMagnitude) = q11EdgeS005G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082F03AtanIndex_exact : atIdx q11EdgeS005G004082F03AtanReduced = q11EdgeS005G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G004082F03AtanReduced = N3.frac (602145398237500000000) (2586890652088970262909) := by simp only [q11EdgeS005G004082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2586890652088970262909 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2586890652088970262909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2586890652088970262909 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (602145398237500000000 : Int) * 8 < (3 : Int) * 2586890652088970262909 := by decide +kernel
  have hBridge25 : q11EdgeS005G004082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G004082F03AtanIndex]
theorem q11EdgeS005G004082F03AtanRatio_exact : (q11EdgeS005G004082F03AtanReduced - (q11EdgeS005G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082F03AtanReduced * ((q11EdgeS005G004082F03AtanIndex : Rat) / 4)) = q11EdgeS005G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G004082F03AtanReduced = N3.frac (602145398237500000000) (2586890652088970262909) := by simp only [q11EdgeS005G004082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G004082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G004082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10347562608355881051636 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 4 - (1 : Int) * 2586890652088970262909) * (10347562608355881051636 : Int) = (-178309059138970262909 : Int) * 2586890652088970262909 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082F03AtanReduced - ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-178309059138970262909) (10347562608355881051636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (1 : Int) * (2586890652088970262909 : Int) = (150536349559375000000 : Int) * 2586890652088970262909 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F03AtanReduced * ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (150536349559375000000) (2586890652088970262909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2586890652088970262909 + (150536349559375000000 : Int) * 1) * (2586890652088970262909 : Int) = (2737427001648345262909 : Int) * 1 * 2586890652088970262909 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082F03AtanReduced * ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2737427001648345262909) (2586890652088970262909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10347562608355881051636 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2586890652088970262909 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10949708006593381051636 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2737427001648345262909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-178309059138970262909 : Int) * 2586890652088970262909 * (10949708006593381051636 : Int) = (-178309059138970262909 : Int) * 10347562608355881051636 * (2737427001648345262909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082F03AtanReduced - ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F03AtanReduced * ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-178309059138970262909) (10949708006593381051636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082F03AtanRatio = N3.frac (-178309059138970262909) (10949708006593381051636) := by simp only [q11EdgeS005G004082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10949708006593381051636 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10949708006593381051636 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-178309059138970262909 : Int) * 10949708006593381051636 = (-178309059138970262909 : Int) * 10949708006593381051636 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082F03AtanReduced - ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F03AtanReduced * ((q11EdgeS005G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082F03AtanDown_exact : rdn q11EdgeS005G004082F03AtanRatio = q11EdgeS005G004082F03AtanDown := by
  have hBridge1 : q11EdgeS005G004082F03AtanRatio = N3.frac (-178309059138970262909) (10949708006593381051636) := by simp only [q11EdgeS005G004082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10949708006593381051636 : Nat) := by decide +kernel
  have hInt3 : (-17904850408 : Int) * 10949708006593381051636 ≤ (-178309059138970262909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-178309059138970262909 : Int) * 1099511627776 < ((-17904850408 : Int)+1) * 10949708006593381051636 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082F03AtanRatio) = N3.frac (-17904850408) 1099511627776 := root129_rdn_cert (-17904850408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-17904850408 : Int) * 137438953472 = (-2238106301 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082F03AtanRatio) = q11EdgeS005G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082F03AtanUp_exact : rup q11EdgeS005G004082F03AtanRatio = q11EdgeS005G004082F03AtanUp := by
  have hBridge1 : q11EdgeS005G004082F03AtanRatio = N3.frac (-178309059138970262909) (10949708006593381051636) := by simp only [q11EdgeS005G004082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10949708006593381051636 : Nat) := by decide +kernel
  have hInt3 : ((-17904850407 : Int)-1) * 10949708006593381051636 < (-178309059138970262909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-178309059138970262909 : Int) * 1099511627776 ≤ (-17904850407 : Int) * 10949708006593381051636 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082F03AtanRatio) = N3.frac (-17904850407) 1099511627776 := root129_rup_cert (-17904850407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F03AtanUp = N3.frac (-17904850407) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-17904850407 : Int) * 1099511627776 = (-17904850407 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082F03AtanRatio) = q11EdgeS005G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082F03AtanH0 : Rat := ((8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G004082F03AtanH1 : Rat := ((147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G004082F03AtanH2 : Rat := ((4669926222250347541721167498287227521285494744372465947903953737412477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G004082F03AtanH3 : Rat := ((35317096266170752325134537740271909269317811439 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G004082F03AtanH4 : Rat := ((207739043167933206279215 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F03AtanP1 : Rat := ((5009119814575902601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G004082F03AtanP2 : Rat := ((25091281316776924855538136233838565201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G004082F03AtanP3 : Rat := ((125685234416965439084619701802638056137419966527363987801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G004082F03AtanP4 : Rat := ((629572398117638772080003685850305349832378306362559896636485247262328170401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G004082F03AtanP5 : Rat := ((3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G004082F03AtanP6 : Rat := ((15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G004082F03AtanH6_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 6 0 = q11EdgeS005G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082F03AtanH5_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 5 1 = q11EdgeS005G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5009119814575902601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH6)) = q11EdgeS005G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 5 0 q11EdgeS005G004082F03AtanH6 q11EdgeS005G004082F03AtanH5 q11EdgeS005G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6026c1f33683683 : q11EdgeS005G004082F03AtanH4 = N3.frac (207739043167933206279215) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanH4_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 4 2 = q11EdgeS005G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH4 = N3.frac (207739043167933206279215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c6026c1f33683683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5009119814575902601 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-5009119814575902601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH5) = N3.frac (-5009119814575902601) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-5009119814575902601 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207739043167933206279215 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH5)) = N3.frac (207739043167933206279215) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207739043167933206279215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207739043167933206279215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH5)) = q11EdgeS005G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 4 1 q11EdgeS005G004082F03AtanH5 q11EdgeS005G004082F03AtanH4 q11EdgeS005G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_184d17bebd302c53 : q11EdgeS005G004082F03AtanH3 = N3.frac (35317096266170752325134537740271909269317811439) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanH3_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 3 3 = q11EdgeS005G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH3 = N3.frac (35317096266170752325134537740271909269317811439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_184d17bebd302c53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH4 = N3.frac (207739043167933206279215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c6026c1f33683683
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5009119814575902601 : Int) * (207739043167933206279215 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-1040589757393533008291429086156479450738215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH4) = N3.frac (-1040589757393533008291429086156479450738215) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-1040589757393533008291429086156479450738215 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35317096266170752325134537740271909269317811439 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH4)) = N3.frac (35317096266170752325134537740271909269317811439) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35317096266170752325134537740271909269317811439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35317096266170752325134537740271909269317811439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH4)) = q11EdgeS005G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 3 2 q11EdgeS005G004082F03AtanH4 q11EdgeS005G004082F03AtanH3 q11EdgeS005G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f89c9ec89d4c69a : q11EdgeS005G004082F03AtanH2 = N3.frac (4669926222250347541721167498287227521285494744372465947903953737412477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanH2_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 2 4 = q11EdgeS005G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH2 = N3.frac (4669926222250347541721167498287227521285494744372465947903953737412477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f89c9ec89d4c69a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH3 = N3.frac (35317096266170752325134537740271909269317811439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_184d17bebd302c53
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5009119814575902601 : Int) * (35317096266170752325134537740271909269317811439 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-176907566700160540978573107784698584428105366537646889449347652839 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH3) = N3.frac (-176907566700160540978573107784698584428105366537646889449347652839) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-176907566700160540978573107784698584428105366537646889449347652839 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4669926222250347541721167498287227521285494744372465947903953737412477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH3)) = N3.frac (4669926222250347541721167498287227521285494744372465947903953737412477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4669926222250347541721167498287227521285494744372465947903953737412477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4669926222250347541721167498287227521285494744372465947903953737412477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH3)) = q11EdgeS005G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 2 3 q11EdgeS005G004082F03AtanH3 q11EdgeS005G004082F03AtanH2 q11EdgeS005G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d3722dcca4b1eb45 : q11EdgeS005G004082F03AtanH1 = N3.frac (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanH1_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 1 5 = q11EdgeS005G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH1 = N3.frac (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d3722dcca4b1eb45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH2 = N3.frac (4669926222250347541721167498287227521285494744372465947903953737412477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f89c9ec89d4c69a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5009119814575902601 : Int) * (4669926222250347541721167498287227521285494744372465947903953737412477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-23392219972481806197493771001314538819017555849416083462541919687194009087078794514152677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH2) = N3.frac (-23392219972481806197493771001314538819017555849416083462541919687194009087078794514152677) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-23392219972481806197493771001314538819017555849416083462541919687194009087078794514152677 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH2)) = N3.frac (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH2)) = q11EdgeS005G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 1 4 q11EdgeS005G004082F03AtanH2 q11EdgeS005G004082F03AtanH1 q11EdgeS005G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e4072a779488f54f : q11EdgeS005G004082F03AtanH0 = N3.frac (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanH0_exact : hsum (-q11EdgeS005G004082F03AtanDown ^ 2) 0 6 = q11EdgeS005G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge8 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (-5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F03AtanH0 = N3.frac (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e4072a779488f54f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F03AtanH1 = N3.frac (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d3722dcca4b1eb45
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5009119814575902601 : Int) * (147025142321673232546305929361050671462083857111910357009333846768082206067578789683099845403 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-736466553644335512656577496563618715939479948176625550878129477467354384825013924663890823299433281752285593203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH1) = N3.frac (-736466553644335512656577496563618715939479948176625550878129477467354384825013924663890823299433281752285593203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-736466553644335512656577496563618715939479948176625550878129477467354384825013924663890823299433281752285593203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH1)) = N3.frac (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F03AtanDown ^ 2)) * q11EdgeS005G004082F03AtanH1)) = q11EdgeS005G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F03AtanDown ^ 2) 0 5 q11EdgeS005G004082F03AtanH1 q11EdgeS005G004082F03AtanH0 q11EdgeS005G004082F03AtanH1_exact hBridge33
theorem q11EdgeS005G004082F03AtanP0_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b5609b21427dd5a : q11EdgeS005G004082F03AtanP1 = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP1_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP1 = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b5609b21427dd5a
  have hBridge2 : q11EdgeS005G004082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP0 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5009119814575902601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (5009119814575902601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP0 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 0 q11EdgeS005G004082F03AtanP0 q11EdgeS005G004082F03AtanP1 q11EdgeS005G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b497a8b8fc7844dc : q11EdgeS005G004082F03AtanP2 = N3.frac (25091281316776924855538136233838565201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP2_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP2 = N3.frac (25091281316776924855538136233838565201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b497a8b8fc7844dc
  have hBridge2 : q11EdgeS005G004082F03AtanP1 = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b5609b21427dd5a
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5009119814575902601 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (25091281316776924855538136233838565201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP1 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (25091281316776924855538136233838565201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25091281316776924855538136233838565201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (25091281316776924855538136233838565201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP1 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 1 q11EdgeS005G004082F03AtanP1 q11EdgeS005G004082F03AtanP2 q11EdgeS005G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9c303bce38258bd : q11EdgeS005G004082F03AtanP3 = N3.frac (125685234416965439084619701802638056137419966527363987801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP3_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP3 = N3.frac (125685234416965439084619701802638056137419966527363987801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d9c303bce38258bd
  have hBridge2 : q11EdgeS005G004082F03AtanP2 = N3.frac (25091281316776924855538136233838565201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b497a8b8fc7844dc
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25091281316776924855538136233838565201 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (125685234416965439084619701802638056137419966527363987801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP2 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (125685234416965439084619701802638056137419966527363987801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125685234416965439084619701802638056137419966527363987801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (125685234416965439084619701802638056137419966527363987801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP2 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 2 q11EdgeS005G004082F03AtanP2 q11EdgeS005G004082F03AtanP3 q11EdgeS005G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6637e70d2547318 : q11EdgeS005G004082F03AtanP4 = N3.frac (629572398117638772080003685850305349832378306362559896636485247262328170401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP4_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP4 = N3.frac (629572398117638772080003685850305349832378306362559896636485247262328170401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6637e70d2547318
  have hBridge2 : q11EdgeS005G004082F03AtanP3 = N3.frac (125685234416965439084619701802638056137419966527363987801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d9c303bce38258bd
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125685234416965439084619701802638056137419966527363987801 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (629572398117638772080003685850305349832378306362559896636485247262328170401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP3 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (629572398117638772080003685850305349832378306362559896636485247262328170401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629572398117638772080003685850305349832378306362559896636485247262328170401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (629572398117638772080003685850305349832378306362559896636485247262328170401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP3 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 3 q11EdgeS005G004082F03AtanP3 q11EdgeS005G004082F03AtanP4 q11EdgeS005G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0b2f36f9c4bd27a : q11EdgeS005G004082F03AtanP5 = N3.frac (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP5_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP5 = N3.frac (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0b2f36f9c4bd27a
  have hBridge2 : q11EdgeS005G004082F03AtanP4 = N3.frac (629572398117638772080003685850305349832378306362559896636485247262328170401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6637e70d2547318
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629572398117638772080003685850305349832378306362559896636485247262328170401 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP4 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP4 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 4 q11EdgeS005G004082F03AtanP4 q11EdgeS005G004082F03AtanP5 q11EdgeS005G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4b3b7257882d8c9 : q11EdgeS005G004082F03AtanP6 = N3.frac (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanP6_exact : (q11EdgeS005G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G004082F03AtanP6 = N3.frac (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d4b3b7257882d8c9
  have hBridge2 : q11EdgeS005G004082F03AtanP5 = N3.frac (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0b2f36f9c4bd27a
  have hBridge3 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2238106301 : Int) * (-2238106301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (5009119814575902601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F03AtanDown ^ 2) = (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanDown) := pow_two q11EdgeS005G004082F03AtanDown
  have hBridge10 : (q11EdgeS005G004082F03AtanDown ^ 2) = N3.frac (5009119814575902601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3153603574121133057714332128805116268566345500757142626653783300871660299522520348063507113001 : Int) * (5009119814575902601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F03AtanP5 * (q11EdgeS005G004082F03AtanDown ^ 2)) = N3.frac (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F03AtanP5 * (q11EdgeS005G004082F03AtanDown ^ 2)) = q11EdgeS005G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F03AtanDown ^ 2) 5 q11EdgeS005G004082F03AtanP5 q11EdgeS005G004082F03AtanP6 q11EdgeS005G004082F03AtanP5_exact hBridge19
def q11EdgeS005G004082F03AtanSeries : QI := ⟨((-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909 : Rat) / (45045 * 2 ^ 481)), ((-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G004082F03AtanShifted : QI := ⟨((6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082F03AtanPositive : QI := ⟨((35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082F03AtanValue : QI := ⟨((1475655205499 : Rat) / 1099511627776), ((1475655205501 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_380db947b8bc7186 : q11EdgeS005G004082F03AtanSeries.lo = N3.frac (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39a3315ae8d1f97e : q11EdgeS005G004082F03AtanSeries.hi = N3.frac (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanSeries_exact : atser q11EdgeS005G004082F03AtanRatio = q11EdgeS005G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082F03AtanRatio q11EdgeS005G004082F03AtanDown q11EdgeS005G004082F03AtanUp q11EdgeS005G004082F03AtanH0 q11EdgeS005G004082F03AtanP6 q11EdgeS005G004082F03AtanSeries
    q11EdgeS005G004082F03AtanDown_exact q11EdgeS005G004082F03AtanUp_exact q11EdgeS005G004082F03AtanH0_exact q11EdgeS005G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03AtanDown = N3.frac (-2238106301) (137438953472) := by simp only [q11EdgeS005G004082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F03AtanUp = N3.frac (-17904850407) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F03AtanH0 = N3.frac (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e4072a779488f54f
  have hBridge7 : q11EdgeS005G004082F03AtanP6 = N3.frac (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d4b3b7257882d8c9
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2238106301 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2238106301 : Int) * (8332268383941159770355682896807490448337362312786367606897903404074255420165824080835494347285601488068038118850957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-18648502371721796895280766902502777156421165565967102207900488672347940127756533340175453243109786937020052430508513741580057 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) = N3.frac (-18648502371721796895280766902502777156421165565967102207900488672347940127756533340175453243109786937020052430508513741580057) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082F03AtanDown) = N3.frac (2238106301) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2238106301) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2238106301 : Int) * (15796778150447553736386523435179275033406160102587128048146156358476442806877786148386548536588445161373276815601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) = N3.frac (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat)) = N3.frac (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-18648502371721796895280766902502777156421165565967102207900488672347940127756533340175453243109786937020052430508513741580057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) - (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat))) = N3.frac (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-18648502371721796895280766902502777156421165565967102207900488672347940127756533340175453243109786937020052430508513741580057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (35354868714015795987442771071758900516878312417815057686049743914837341406139299315634455263380928159462492654013813201901 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-4579383252908573154096977464760670623623611009837534022089125692122500773610527173910007123961065798042577314540305744592447581461001032041012167979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) + (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat))) = N3.frac (-4579383252908573154096977464760670623623611009837534022089125692122500773610527173910007123961065798042577314540305744592447581461001032041012167979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-17904850407 : Int) * 137438953472 - (-2238106301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082F03AtanUp - q11EdgeS005G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4579383252908573154096977464760670623623611009837534022089125692122500773610527173910007123961065798042577314540305744592447581461001032041012167979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) + (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F03AtanUp - q11EdgeS005G004082F03AtanDown)) = N3.frac (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082F03AtanSeries.lo = N3.frac (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_380db947b8bc7186
  have hBridge53 : q11EdgeS005G004082F03AtanSeries.hi = N3.frac (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39a3315ae8d1f97e
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) - (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat))) = q11EdgeS005G004082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082F03AtanDown * q11EdgeS005G004082F03AtanH0) + (((-q11EdgeS005G004082F03AtanDown) * q11EdgeS005G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F03AtanUp - q11EdgeS005G004082F03AtanDown)) = q11EdgeS005G004082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ae5d3f8fb6917534 : q11EdgeS005G004082F03AtanShifted.lo = N3.frac (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4614d4d4b3a15f1 : q11EdgeS005G004082F03AtanShifted.hi = N3.frac (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanShifted_exact : atanS q11EdgeS005G004082F03AtanReduced = q11EdgeS005G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082F03AtanReduced q11EdgeS005G004082F03AtanRatio q11EdgeS005G004082F03AtanIndex q11EdgeS005G004082F03AtanSeries q11EdgeS005G004082F03AtanShifted
    q11EdgeS005G004082F03AtanIndex_exact q11EdgeS005G004082F03AtanRatio_exact q11EdgeS005G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F03AtanSeries.lo = N3.frac (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_380db947b8bc7186
  have hBridge9 : q11EdgeS005G004082F03AtanSeries.hi = N3.frac (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39a3315ae8d1f97e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-4579383252908573154097222474000858753089803988241061311269707658827556231960291498635336946737010343386834661315280974424592656535093347766501341909 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G004082F03AtanSeries.lo) = N3.frac (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-4579383252652788385847792993004465225761773789134723279181623801299221664062934230682913300084282392734753253519332715016242425328063015397567268139 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G004082F03AtanSeries.hi) = N3.frac (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082F03AtanShifted.lo = N3.frac (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae5d3f8fb6917534
  have hBridge21 : q11EdgeS005G004082F03AtanShifted.hi = N3.frac (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4614d4d4b3a15f1
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G004082F03AtanSeries.lo) = q11EdgeS005G004082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G004082F03AtanSeries.hi) = q11EdgeS005G004082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7ae754358f624625 : q11EdgeS005G004082F03AtanPositive.lo = N3.frac (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_480d4dc45a60dd3b : q11EdgeS005G004082F03AtanPositive.hi = N3.frac (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F03AtanPositive_exact : atanP q11EdgeS005G004082F03AtanMagnitude = q11EdgeS005G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082F03AtanMagnitude q11EdgeS005G004082F03AtanReduced q11EdgeS005G004082F03AtanShifted q11EdgeS005G004082F03AtanPositive
    q11EdgeS005G004082F03AtanReduced_exact q11EdgeS005G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03AtanMagnitude = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (2586890652088970262909 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082F03AtanShifted.lo = N3.frac (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae5d3f8fb6917534
  have hBridge24 : q11EdgeS005G004082F03AtanShifted.hi = N3.frac (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4614d4d4b3a15f1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (6133843049130186888729947088407381565377145617774767316074919227454768877129774038262566669104047326887286124655080055183587720803419448259772500604482354310713541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F03AtanShifted.hi) = N3.frac (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (6133843049105793352275564560598970061816281513697383250727451206932297537917436528254925532309644887761714095403416061083786862529294789896216984358841202572881723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F03AtanShifted.lo) = N3.frac (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082F03AtanPositive.lo = N3.frac (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ae754358f624625
  have hBridge46 : q11EdgeS005G004082F03AtanPositive.hi = N3.frac (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_480d4dc45a60dd3b
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F03AtanShifted.hi) = q11EdgeS005G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F03AtanShifted.lo) = q11EdgeS005G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082F03AtanValue_exact : atanI q11EdgeS005G004082F03AtanArgument = q11EdgeS005G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082F03AtanArgument q11EdgeS005G004082F03AtanMagnitude q11EdgeS005G004082F03AtanPositive q11EdgeS005G004082F03AtanValue
    q11EdgeS005G004082F03AtanMagnitude_exact q11EdgeS005G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03AtanArgument = N3.frac (2586890652088970262909) (602145398237500000000) := by simp only [q11EdgeS005G004082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (2586890652088970262909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F03AtanPositive.lo = N3.frac (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7ae754358f624625
  have hBridge10 : q11EdgeS005G004082F03AtanPositive.hi = N3.frac (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_480d4dc45a60dd3b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1475655205499 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16603962440520549784268195457846055202072259990804586016596395664088842650173455132501766031167536086169027971367138420569209281926931125504334936928423523337109504 rfl
  have hInt13 : (35996448970262789710413362757460749916842455865040150079165312056283001757822222965489411135572901238517963169030863601436030866806696080631090145578267357393022779 : Int) * 1099511627776 < ((1475655205499 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10217014474645135881355287668991327351494787764693084250594675893208839153555858214040437569238156174743753574722751359155952092064756803958449063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS005G004082F03AtanPositive.lo) = N3.frac (1475655205499) 1099511627776 := root129_rdn_cert (1475655205499 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1475655205501 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16603962646976072770926541010802113905356848405024474998182213712729893852738685159880640243661197083709164493420640805794672445398252579339873479050480458705928191 rfl
  have hInt17 : (35996448970287183247001850169844989848731437384751721057280615315582961448370515833283540681385950244376246216284556056840395632811270187893271468693866948778168517 : Int) * 1099511627776 ≤ (1475655205501 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10217014268189612894696942116035268648210199350473195269008857844567787950990628186661563356744495177203617052669248973930488928593435350122910520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS005G004082F03AtanPositive.hi) = N3.frac (1475655205501) 1099511627776 := root129_rup_cert (1475655205501 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082F03AtanValue.lo = N3.frac (1475655205499) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082F03AtanValue.hi = N3.frac (1475655205501) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1475655205499 : Int) * 1099511627776 = (1475655205499 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082F03AtanPositive.lo) = q11EdgeS005G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1475655205501 : Int) * 1099511627776 = (1475655205501 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082F03AtanPositive.hi) = q11EdgeS005G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082F03 : EV := ⟨⟨((610873409197 : Rat) / 137438953472), ((4886987273611 : Rat) / 1099511627776)⟩, ⟨((882175484283 : Rat) / 549755813888), ((3528701937145 : Rat) / 2199023255552)⟩, ⟨((1475655205499 : Rat) / 1099511627776), ((1475655205501 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082F03AtU_exact : edge q11EdgeS005G004082F03U q11EdgeS005G004082Y = q11EdgeS005G004082F03 := by
  refine q11Edge082_exact q11EdgeS005G004082F03U q11EdgeS005G004082Y q11EdgeS005G004082F03LogArgument q11EdgeS005G004082F03AtanArgument q11EdgeS005G004082F03LogValue q11EdgeS005G004082F03AtanValue q11EdgeS005G004082F03
    q11EdgeS005G004082F03LogArgument_exact q11EdgeS005G004082F03AtanArgument_exact q11EdgeS005G004082F03LogValue_exact q11EdgeS005G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F03U = N3.frac (2586890652088970262909) (533749224457869205000) := by simp only [q11EdgeS005G004082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (2586890652088970262909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082F03LogValue.lo = N3.frac (882175484283) (274877906944) := by simp only [q11EdgeS005G004082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082F03LogValue.hi = N3.frac (3528701937145) (1099511627776) := by simp only [q11EdgeS005G004082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (882175484283 : Int) * (549755813888 : Int) = (882175484283 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) = N3.frac (882175484283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3528701937145 : Int) * (2199023255552 : Int) = (3528701937145 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) = N3.frac (3528701937145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082F03AtanValue.lo = N3.frac (1475655205499) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082F03AtanValue.hi = N3.frac (1475655205501) (1099511627776) := by simp only [q11EdgeS005G004082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((882175484283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (332419670395 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (332419670395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2586890652088970262909 : Int) * (332419670395 : Int) * (58686347860784936072205303808000 : Int) = (171986667583064422602233254775811 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (171986667583064422602233254775811) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (1475655205499 : Int) * (3667896741299058504512831488 : Int) = (5553493696102720343175078125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.lo) = N3.frac (5553493696102720343175078125) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((171986667583064422602233254775811 : Int) * 3667896741299058504512831488 + (5553493696102720343175078125 : Int) * 58686347860784936072205303808000) * (58686347860784936072205303808000 : Int) = (260842566720707948093034504775811 : Int) * 58686347860784936072205303808000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.lo)) = N3.frac (260842566720707948093034504775811) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3528701937145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1329678681593 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (1329678681593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2586890652088970262909 : Int) * (1329678681593 : Int) * (1173726957215698721444106076160000 : Int) = (3439733351694918030521821708934037 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (3439733351694918030521821708934037) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (1475655205501 : Int) * (3667896741299058504512831488 : Int) = (5553493696110247160653046875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.hi) = N3.frac (5553493696110247160653046875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3439733351694918030521821708934037 : Int) * 3667896741299058504512831488 + (5553493696110247160653046875 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (5216851334450197121930796708934037 : Int) * 1173726957215698721444106076160000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.hi)) = N3.frac (5216851334450197121930796708934037) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58686347860784936072205303808000 : Nat) := by decide +kernel
  have hInt79 : (4886987273576 : Int) * 58686347860784936072205303808000 ≤ (260842566720707948093034504775811 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (260842566720707948093034504775811 : Int) * 1099511627776 < ((4886987273576 : Int)+1) * 58686347860784936072205303808000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.lo))) = N3.frac (4886987273576) 1099511627776 := root129_rdn_cert (4886987273576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt83 : ((4886987273611 : Int)-1) * 1173726957215698721444106076160000 < (5216851334450197121930796708934037 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5216851334450197121930796708934037 : Int) * 1099511627776 ≤ (4886987273611 : Int) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.hi))) = N3.frac (4886987273611) 1099511627776 := root129_rup_cert (4886987273611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082F03.g.lo = N3.frac (610873409197) (137438953472) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4886987273576 : Int) * 137438953472 = (610873409197 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.lo))) = q11EdgeS005G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082F03.g.hi = N3.frac (4886987273611) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4886987273611 : Int) * 1099511627776 = (4886987273611 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F03AtanValue.hi))) = q11EdgeS005G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082F03.l.lo = N3.frac (882175484283) (549755813888) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (882175484283 : Int) * 549755813888 = (882175484283 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.lo) = q11EdgeS005G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082F03.l.hi = N3.frac (3528701937145) (2199023255552) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3528701937145 : Int) * 2199023255552 = (3528701937145 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F03LogValue.hi) = q11EdgeS005G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082F03.a.lo = N3.frac (1475655205499) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1475655205499 : Int) * 1099511627776 = (1475655205499 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082F03AtanValue.lo = q11EdgeS005G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082F03.a.hi = N3.frac (1475655205501) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1475655205501 : Int) * 1099511627776 = (1475655205501 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082F03AtanValue.hi = q11EdgeS005G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082F03_exact : edge (q11EdgeS005G004082X + frequencyEdge 3) q11EdgeS005G004082Y = q11EdgeS005G004082F03 := by
  rw [q11EdgeS005G004082F03U_exact]
  exact q11EdgeS005G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
