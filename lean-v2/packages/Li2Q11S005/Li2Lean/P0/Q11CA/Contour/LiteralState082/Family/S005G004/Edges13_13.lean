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

def q11EdgeS005G004082F04U : Rat := ((3120639876546839467909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082F04LogArgument : Rat := ((10100972319712870943060335132230998240832281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082F04AtanArgument : Rat := ((3120639876546839467909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082F04U_exact : q11EdgeS005G004082X + frequencyEdge 4 = q11EdgeS005G004082F04U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 2 + (9 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (3120639876546839467909 : Int) * 533749224457869205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X + frequencyEdge 4) = N3.frac (3120639876546839467909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082F04U = N3.frac (3120639876546839467909) (533749224457869205000) := by simp only [q11EdgeS005G004082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3120639876546839467909 : Int) * 533749224457869205000 = (3120639876546839467909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X + frequencyEdge 4) = q11EdgeS005G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082F04LogArgument_exact : q11EdgeS005G004082F04U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082F04LogArgument := by
  have hBridge1 : q11EdgeS005G004082F04U = N3.frac (3120639876546839467909) (533749224457869205000) := by simp only [q11EdgeS005G004082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3120639876546839467909 : Int) * (3120639876546839467909 : Int) * (284888234609376841934138048887332025000000 : Int) = (9738393239094273474953928882230998240832281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04U * q11EdgeS005G004082F04U) = N3.frac (9738393239094273474953928882230998240832281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04U ^ 2) = (q11EdgeS005G004082F04U * q11EdgeS005G004082F04U) := pow_two q11EdgeS005G004082F04U
  have hBridge8 : (q11EdgeS005G004082F04U ^ 2) = N3.frac (9738393239094273474953928882230998240832281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9738393239094273474953928882230998240832281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082F04U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082F04LogArgument = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 = (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082F04U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082F04AtanArgument_exact : q11EdgeS005G004082F04U / q11EdgeS005G004082Y = q11EdgeS005G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G004082F04U = N3.frac (3120639876546839467909) (533749224457869205000) := by simp only [q11EdgeS005G004082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3120639876546839467909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (3120639876546839467909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04U / q11EdgeS005G004082Y) = N3.frac (3120639876546839467909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082F04AtanArgument = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3120639876546839467909 : Int) * 602145398237500000000 = (3120639876546839467909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F04U / q11EdgeS005G004082Y) = q11EdgeS005G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082F04LogK : Int := 5
def q11EdgeS005G004082F04LogDown : Rat := ((609127938617 : Rat) / 549755813888)
def q11EdgeS005G004082F04LogUp : Rat := ((1218255877235 : Rat) / 1099511627776)
def q11EdgeS005G004082F04LogY : Rat := ((59372124729 : Rat) / 1158883752505)
theorem q11EdgeS005G004082F04LogK_exact : logRed q11EdgeS005G004082F04LogArgument = q11EdgeS005G004082F04LogK := by
  have hBridge1 : q11EdgeS005G004082F04LogArgument = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (102861167710843766364129130106579055574121 : Int) * 10100972319712870943060335132230998240832281 + (-3647036562409090559313521995471578818765733 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082F04LogArgument.num = (10100972319712870943060335132230998240832281 : Int) ∧ q11EdgeS005G004082F04LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (102861167710843766364129130106579055574121) (-3647036562409090559313521995471578818765733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 10100972319712870943060335132230998240832281 := by decide +kernel
  have hInt6 : (10100972319712870943060335132230998240832281 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10100972319712870943060335132230998240832281 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (10100972319712870943060335132230998240832281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F04LogArgument / pow2z (5 : Int)) = N3.frac (10100972319712870943060335132230998240832281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (10100972319712870943060335132230998240832281 : Int) * 3 ≤ (4 : Int) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (9116423507500058941892417564394624800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 9116423507500058941892417564394624800000000 ≤ (10100972319712870943060335132230998240832281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10100972319712870943060335132230998240832281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G004082F04LogDown_exact : rdn (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK) = q11EdgeS005G004082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogArgument = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9116423507500058941892417564394624800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10100972319712870943060335132230998240832281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK) = N3.frac (10100972319712870943060335132230998240832281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9116423507500058941892417564394624800000000 : Nat) := by decide +kernel
  have hInt17 : (1218255877234 : Int) * 9116423507500058941892417564394624800000000 ≤ (10100972319712870943060335132230998240832281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10100972319712870943060335132230998240832281 : Int) * 1099511627776 < ((1218255877234 : Int)+1) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK)) = N3.frac (1218255877234) 1099511627776 := root129_rdn_cert (1218255877234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F04LogDown = N3.frac (609127938617) (549755813888) := by simp only [q11EdgeS005G004082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218255877234 : Int) * 549755813888 = (609127938617 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK)) = q11EdgeS005G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F04LogUp_exact : rup (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK) = q11EdgeS005G004082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogArgument = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9116423507500058941892417564394624800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10100972319712870943060335132230998240832281 : Int) * 1 * (9116423507500058941892417564394624800000000 : Int) = (10100972319712870943060335132230998240832281 : Int) * 284888234609376841934138048887332025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK) = N3.frac (10100972319712870943060335132230998240832281) (9116423507500058941892417564394624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9116423507500058941892417564394624800000000 : Nat) := by decide +kernel
  have hInt17 : ((1218255877235 : Int)-1) * 9116423507500058941892417564394624800000000 < (10100972319712870943060335132230998240832281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10100972319712870943060335132230998240832281 : Int) * 1099511627776 ≤ (1218255877235 : Int) * 9116423507500058941892417564394624800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK)) = N3.frac (1218255877235) 1099511627776 := root129_rup_cert (1218255877235 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F04LogUp = N3.frac (1218255877235) (1099511627776) := by simp only [q11EdgeS005G004082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218255877235 : Int) * 1099511627776 = (1218255877235 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082F04LogArgument / pow2z q11EdgeS005G004082F04LogK)) = q11EdgeS005G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F04LogY_exact : logCoordinate q11EdgeS005G004082F04LogDown = q11EdgeS005G004082F04LogY := by
  have hBridge1 : q11EdgeS005G004082F04LogDown = N3.frac (609127938617) (549755813888) := by simp only [q11EdgeS005G004082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((609127938617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (59372124729 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082F04LogDown - (1 : Rat)) = N3.frac (59372124729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((609127938617 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1158883752505 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F04LogDown + (1 : Rat)) = N3.frac (1158883752505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59372124729 : Int) * 549755813888 * (1158883752505 : Int) = (59372124729 : Int) * 549755813888 * (1158883752505 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082F04LogDown - (1 : Rat)) / (q11EdgeS005G004082F04LogDown + (1 : Rat))) = N3.frac (59372124729) (1158883752505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082F04LogDown = ((q11EdgeS005G004082F04LogDown - (1 : Rat)) / (q11EdgeS005G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082F04LogDown = N3.frac (59372124729) (1158883752505) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59372124729 : Int) * 1158883752505 = (59372124729 : Int) * 1158883752505 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082F04LogDown = q11EdgeS005G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082F04LogH0 : Rat := ((336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732 : Rat) / 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125)
def q11EdgeS005G004082F04LogH1 : Rat := ((250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181 : Rat) / 751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375)
def q11EdgeS005G004082F04LogH2 : Rat := ((37374473705674087639342063930922718403571966482315405511539153466211880672 : Rat) / 186521959764432787480939330817215460225072181745786304858438201523141828125)
def q11EdgeS005G004082F04LogH3 : Rat := ((19881070848655763050924098151780167032550312964567 : Rat) / 138883362180805767048488464448543078888659158798125)
def q11EdgeS005G004082F04LogH4 : Rat := ((14804852512774294431436244 : Rat) / 132958143630186939283727475)
def q11EdgeS005G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F04LogP1 : Rat := ((3525049194835933323441 : Rat) / 1343011551820070093775025)
def q11EdgeS005G004082F04LogP2 : Rat := ((12425971826013461812765661234347115520080481 : Rat) / 1803680028322152818811538499331728297255313750625)
def q11EdgeS005G004082F04LogP3 : Rat := ((43802161980342745721743037596163084355634312980695141654123855121 : Rat) / 2422363113823802434817393906717083899026911451243977985174522097703140625)
def q11EdgeS005G004082F04LogP4 : Rat := ((154404775820880326488306168496918219633545963066585771871194378907827850808336717191361 : Rat) / 3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625)
def q11EdgeS005G004082F04LogP5 : Rat := ((544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201 : Rat) / 4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625)
def q11EdgeS005G004082F04LogP6 : Rat := ((1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641 : Rat) / 5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625)
theorem q11EdgeS005G004082F04LogH6_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 6 0 = q11EdgeS005G004082F04LogH6 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082F04LogH5_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 5 1 = q11EdgeS005G004082F04LogH5 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1343011551820070093775025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH6)) = q11EdgeS005G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 5 0 q11EdgeS005G004082F04LogH6 q11EdgeS005G004082F04LogH5 q11EdgeS005G004082F04LogH6_exact hBridge32
theorem q11EdgeS005G004082F04LogH4_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 4 2 = q11EdgeS005G004082F04LogH4 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH4 = N3.frac (14804852512774294431436244) (132958143630186939283727475) := by simp only [q11EdgeS005G004082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14773127070020771031525275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (1 : Int) * (14773127070020771031525275 : Int) = (3525049194835933323441 : Int) * 1343011551820070093775025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH5) = N3.frac (3525049194835933323441) (14773127070020771031525275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14773127070020771031525275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (132958143630186939283727475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14773127070020771031525275 + (3525049194835933323441 : Int) * 9) * (132958143630186939283727475 : Int) = (14804852512774294431436244 : Int) * 9 * 14773127070020771031525275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH5)) = N3.frac (14804852512774294431436244) (132958143630186939283727475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132958143630186939283727475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132958143630186939283727475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14804852512774294431436244 : Int) * 132958143630186939283727475 = (14804852512774294431436244 : Int) * 132958143630186939283727475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH5)) = q11EdgeS005G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 4 1 q11EdgeS005G004082F04LogH5 q11EdgeS005G004082F04LogH4 q11EdgeS005G004082F04LogH5_exact hBridge32
theorem q11EdgeS005G004082F04LogH3_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 3 3 = q11EdgeS005G004082F04LogH3 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH3 = N3.frac (19881070848655763050924098151780167032550312964567) (138883362180805767048488464448543078888659158798125) := by simp only [q11EdgeS005G004082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH4 = N3.frac (14804852512774294431436244) (132958143630186939283727475) := by simp only [q11EdgeS005G004082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (132958143630186939283727475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19840480311543681006926923492649011269808451256875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (14804852512774294431436244 : Int) * (19840480311543681006926923492649011269808451256875 : Int) = (5798648158868863428167808447307966105980243956 : Int) * 1343011551820070093775025 * 132958143630186939283727475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH4) = N3.frac (5798648158868863428167808447307966105980243956) (19840480311543681006926923492649011269808451256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19840480311543681006926923492649011269808451256875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (138883362180805767048488464448543078888659158798125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19840480311543681006926923492649011269808451256875 + (5798648158868863428167808447307966105980243956 : Int) * 7) * (138883362180805767048488464448543078888659158798125 : Int) = (19881070848655763050924098151780167032550312964567 : Int) * 7 * 19840480311543681006926923492649011269808451256875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH4)) = N3.frac (19881070848655763050924098151780167032550312964567) (138883362180805767048488464448543078888659158798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138883362180805767048488464448543078888659158798125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (138883362180805767048488464448543078888659158798125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19881070848655763050924098151780167032550312964567 : Int) * 138883362180805767048488464448543078888659158798125 = (19881070848655763050924098151780167032550312964567 : Int) * 138883362180805767048488464448543078888659158798125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH4)) = q11EdgeS005G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 3 2 q11EdgeS005G004082F04LogH4 q11EdgeS005G004082F04LogH3 q11EdgeS005G004082F04LogH4_exact hBridge32
theorem q11EdgeS005G004082F04LogH2_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 2 4 = q11EdgeS005G004082F04LogH2 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH2 = N3.frac (37374473705674087639342063930922718403571966482315405511539153466211880672) (186521959764432787480939330817215460225072181745786304858438201523141828125) := by simp only [q11EdgeS005G004082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH3 = N3.frac (19881070848655763050924098151780167032550312964567) (138883362180805767048488464448543078888659158798125) := by simp only [q11EdgeS005G004082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (138883362180805767048488464448543078888659158798125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (19881070848655763050924098151780167032550312964567 : Int) * (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) = (70081752787530143154197767479626358557530133158144539851513161583515047 : Int) * 1343011551820070093775025 * 138883362180805767048488464448543078888659158798125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH3) = N3.frac (70081752787530143154197767479626358557530133158144539851513161583515047) (186521959764432787480939330817215460225072181745786304858438201523141828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 186521959764432787480939330817215460225072181745786304858438201523141828125 + (70081752787530143154197767479626358557530133158144539851513161583515047 : Int) * 5) * (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) = (37374473705674087639342063930922718403571966482315405511539153466211880672 : Int) * 5 * 186521959764432787480939330817215460225072181745786304858438201523141828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH3)) = N3.frac (37374473705674087639342063930922718403571966482315405511539153466211880672) (186521959764432787480939330817215460225072181745786304858438201523141828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37374473705674087639342063930922718403571966482315405511539153466211880672 : Int) * 186521959764432787480939330817215460225072181745786304858438201523141828125 = (37374473705674087639342063930922718403571966482315405511539153466211880672 : Int) * 186521959764432787480939330817215460225072181745786304858438201523141828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH3)) = q11EdgeS005G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 2 3 q11EdgeS005G004082F04LogH3 q11EdgeS005G004082F04LogH2 q11EdgeS005G004082F04LogH3_exact hBridge32
theorem q11EdgeS005G004082F04LogH1_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 1 5 = q11EdgeS005G004082F04LogH1 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH1 = N3.frac (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181) (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375) := by simp only [q11EdgeS005G004082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH2 = N3.frac (37374473705674087639342063930922718403571966482315405511539153466211880672) (186521959764432787480939330817215460225072181745786304858438201523141828125) := by simp only [q11EdgeS005G004082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (186521959764432787480939330817215460225072181745786304858438201523141828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (37374473705674087639342063930922718403571966482315405511539153466211880672 : Int) * (250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125 : Int) = (131746858443603203876390512089546309869204847814309023279416025507567029428264010678823872432352 : Int) * 1343011551820070093775025 * 186521959764432787480939330817215460225072181745786304858438201523141828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH2) = N3.frac (131746858443603203876390512089546309869204847814309023279416025507567029428264010678823872432352) (250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125 + (131746858443603203876390512089546309869204847814309023279416025507567029428264010678823872432352 : Int) * 3) * (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 : Int) = (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181 : Int) * 3 * 250501146631751553585149549605903306606099653227787510079406369506159067663878399653131760967578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH2)) = N3.frac (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181) (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181 : Int) * 751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 = (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181 : Int) * 751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH2)) = q11EdgeS005G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 1 4 q11EdgeS005G004082F04LogH2 q11EdgeS005G004082F04LogH1 q11EdgeS005G004082F04LogH2_exact hBridge32
theorem q11EdgeS005G004082F04LogH0_exact : hsum (q11EdgeS005G004082F04LogY ^ 2) 0 6 = q11EdgeS005G004082F04LogH0 := by
  have hBridge1 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge8 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F04LogH0 = N3.frac (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732) (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125) := by simp only [q11EdgeS005G004082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F04LogH1 = N3.frac (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181) (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375) := by simp only [q11EdgeS005G004082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3525049194835933323441 : Int) * (250896387207082363196778721142171945535707267771230437149244617582681768752163191685168232584875181 : Int) * (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) = (294807369237190082091925483372887812483300789456551549448571588376897973398959839721581926770363803795508298054495472607 : Int) * 1343011551820070093775025 * 751503439895254660755448648817709919818298959683362530238219108518477202991635198959395282902734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH1) = N3.frac (294807369237190082091925483372887812483300789456551549448571588376897973398959839721581926770363803795508298054495472607) (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 + (294807369237190082091925483372887812483300789456551549448571588376897973398959839721581926770363803795508298054495472607 : Int) * 1) * (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) = (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732 : Int) * 1 * 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH1)) = N3.frac (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732) (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732 : Int) * 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 = (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732 : Int) * 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F04LogY ^ 2) * q11EdgeS005G004082F04LogH1)) = q11EdgeS005G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 0 5 q11EdgeS005G004082F04LogH1 q11EdgeS005G004082F04LogH0 q11EdgeS005G004082F04LogH1_exact hBridge32
theorem q11EdgeS005G004082F04LogP0_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F04LogP0 := by
  have hBridge1 : q11EdgeS005G004082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082F04LogP1_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F04LogP1 := by
  have hBridge1 : q11EdgeS005G004082F04LogP1 = N3.frac (3525049194835933323441) (1343011551820070093775025) := by simp only [q11EdgeS005G004082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3525049194835933323441 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP0 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3525049194835933323441 : Int) * 1343011551820070093775025 = (3525049194835933323441 : Int) * 1343011551820070093775025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP0 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 0 q11EdgeS005G004082F04LogP0 q11EdgeS005G004082F04LogP1 q11EdgeS005G004082F04LogP0_exact hBridge19
theorem q11EdgeS005G004082F04LogP2_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F04LogP2 := by
  have hBridge1 : q11EdgeS005G004082F04LogP2 = N3.frac (12425971826013461812765661234347115520080481) (1803680028322152818811538499331728297255313750625) := by simp only [q11EdgeS005G004082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP1 = N3.frac (3525049194835933323441) (1343011551820070093775025) := by simp only [q11EdgeS005G004082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1803680028322152818811538499331728297255313750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3525049194835933323441 : Int) * (3525049194835933323441 : Int) * (1803680028322152818811538499331728297255313750625 : Int) = (12425971826013461812765661234347115520080481 : Int) * 1343011551820070093775025 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP1 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (12425971826013461812765661234347115520080481) (1803680028322152818811538499331728297255313750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1803680028322152818811538499331728297255313750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1803680028322152818811538499331728297255313750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12425971826013461812765661234347115520080481 : Int) * 1803680028322152818811538499331728297255313750625 = (12425971826013461812765661234347115520080481 : Int) * 1803680028322152818811538499331728297255313750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP1 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 1 q11EdgeS005G004082F04LogP1 q11EdgeS005G004082F04LogP2 q11EdgeS005G004082F04LogP1_exact hBridge19
theorem q11EdgeS005G004082F04LogP3_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F04LogP3 := by
  have hBridge1 : q11EdgeS005G004082F04LogP3 = N3.frac (43802161980342745721743037596163084355634312980695141654123855121) (2422363113823802434817393906717083899026911451243977985174522097703140625) := by simp only [q11EdgeS005G004082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP2 = N3.frac (12425971826013461812765661234347115520080481) (1803680028322152818811538499331728297255313750625) := by simp only [q11EdgeS005G004082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (1803680028322152818811538499331728297255313750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2422363113823802434817393906717083899026911451243977985174522097703140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12425971826013461812765661234347115520080481 : Int) * (3525049194835933323441 : Int) * (2422363113823802434817393906717083899026911451243977985174522097703140625 : Int) = (43802161980342745721743037596163084355634312980695141654123855121 : Int) * 1803680028322152818811538499331728297255313750625 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP2 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (43802161980342745721743037596163084355634312980695141654123855121) (2422363113823802434817393906717083899026911451243977985174522097703140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2422363113823802434817393906717083899026911451243977985174522097703140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2422363113823802434817393906717083899026911451243977985174522097703140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43802161980342745721743037596163084355634312980695141654123855121 : Int) * 2422363113823802434817393906717083899026911451243977985174522097703140625 = (43802161980342745721743037596163084355634312980695141654123855121 : Int) * 2422363113823802434817393906717083899026911451243977985174522097703140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP2 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 2 q11EdgeS005G004082F04LogP2 q11EdgeS005G004082F04LogP3 q11EdgeS005G004082F04LogP2_exact hBridge19
theorem q11EdgeS005G004082F04LogP4_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F04LogP4 := by
  have hBridge1 : q11EdgeS005G004082F04LogP4 = N3.frac (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361) (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625) := by simp only [q11EdgeS005G004082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP3 = N3.frac (43802161980342745721743037596163084355634312980695141654123855121) (2422363113823802434817393906717083899026911451243977985174522097703140625) := by simp only [q11EdgeS005G004082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (2422363113823802434817393906717083899026911451243977985174522097703140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43802161980342745721743037596163084355634312980695141654123855121 : Int) * (3525049194835933323441 : Int) * (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 : Int) = (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361 : Int) * 2422363113823802434817393906717083899026911451243977985174522097703140625 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP3 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361) (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361 : Int) * 3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 = (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361 : Int) * 3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP3 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 3 q11EdgeS005G004082F04LogP3 q11EdgeS005G004082F04LogP4 q11EdgeS005G004082F04LogP3_exact hBridge19
theorem q11EdgeS005G004082F04LogP5_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F04LogP5 := by
  have hBridge1 : q11EdgeS005G004082F04LogP5 = N3.frac (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201) (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625) := by simp only [q11EdgeS005G004082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP4 = N3.frac (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361) (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625) := by simp only [q11EdgeS005G004082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (154404775820880326488306168496918219633545963066585771871194378907827850808336717191361 : Int) * (3525049194835933323441 : Int) * (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 : Int) = (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201 : Int) * 3253261644568201994612331813063679306572722769192045585446835967612455424206212982508204687890625 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP4 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201) (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201 : Int) * 4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 = (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201 : Int) * 4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP4 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 4 q11EdgeS005G004082F04LogP4 q11EdgeS005G004082F04LogP5 q11EdgeS005G004082F04LogP4_exact hBridge19
theorem q11EdgeS005G004082F04LogP6_exact : (q11EdgeS005G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F04LogP6 := by
  have hBridge1 : q11EdgeS005G004082F04LogP6 = N3.frac (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641) (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625) := by simp only [q11EdgeS005G004082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F04LogP5 = N3.frac (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201) (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625) := by simp only [q11EdgeS005G004082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge10 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge9.trans hBridge8
  have hInt11 : (4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (544284430686216980665171559928992681657515955374476797504301701443540936317217960552526267124196119903993201 : Int) * (3525049194835933323441 : Int) * (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 : Int) = (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641 : Int) * 4369167969748254268001338852635285207047249467828570485744721023216480874558174394960666644998190208039297155810556640625 * 1343011551820070093775025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F04LogP5 * (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641) (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641 : Int) * 5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 = (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641 : Int) * 5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F04LogP5 * (q11EdgeS005G004082F04LogY ^ 2)) = q11EdgeS005G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04LogY ^ 2) 5 q11EdgeS005G004082F04LogP5 q11EdgeS005G004082F04LogP6 q11EdgeS005G004082F04LogP5_exact hBridge19
def q11EdgeS005G004082F04LogPositive : QI := ⟨((3923376371989 : Rat) / 1099511627776), ((3923376371991 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F04LogPositive_exact : logPos q11EdgeS005G004082F04LogArgument q11EdgeS005G004082F04LogK = q11EdgeS005G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082F04LogArgument q11EdgeS005G004082F04LogK q11EdgeS005G004082F04LogDown q11EdgeS005G004082F04LogUp q11EdgeS005G004082F04LogY q11EdgeS005G004082F04LogH0 q11EdgeS005G004082F04LogP6 q11EdgeS005G004082F04LogPositive
    q11EdgeS005G004082F04LogDown_exact q11EdgeS005G004082F04LogUp_exact q11EdgeS005G004082F04LogY_exact q11EdgeS005G004082F04LogH0_exact q11EdgeS005G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04LogDown = N3.frac (609127938617) (549755813888) := by simp only [q11EdgeS005G004082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F04LogUp = N3.frac (1218255877235) (1099511627776) := by simp only [q11EdgeS005G004082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F04LogY = N3.frac (59372124729) (1158883752505) := by simp only [q11EdgeS005G004082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082F04LogH0 = N3.frac (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732) (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125) := by simp only [q11EdgeS005G004082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F04LogP6 = N3.frac (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641) (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625) := by simp only [q11EdgeS005G004082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (609127938617 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1158883752505 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1158883752505 ≤ (59372124729 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59372124729 : Int) * (336720741039852768718195017136289848755121509812256478951792090376045925314378388251692913591631009822821389295467356800732 : Int) * (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) = (19991825835859447744132664009162093292585619658124089041264163167882239191597492204381499911167735685744775715939553342321006702501628 : Int) * 1158883752505 * 336425933670615578636103091652916960942638209022799927402343518787669027340979428411971331664860646019025880997412861328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0) = N3.frac (19991825835859447744132664009162093292585619658124089041264163167882239191597492204381499911167735685744775715939553342321006702501628) (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (19991825835859447744132664009162093292585619658124089041264163167882239191597492204381499911167735685744775715939553342321006702501628 : Int) * (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) = (39983651671718895488265328018324186585171239316248178082528326335764478383194984408762999822335471371489551431879106684642013405003256 : Int) * 1 * 389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) = N3.frac (39983651671718895488265328018324186585171239316248178082528326335764478383194984408762999822335471371489551431879106684642013405003256) (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6800147978936975776162308710418130069679630575167407442050924107439671035376000387660480541169063245429464599619499615473860384861881206448812568970947265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59372124729 : Int) * (1918629394152183527643598556078503650638602356884273636326910559250695909852664622286791457385825549491077590583351960358997924641 : Int) * (6800147978936975776162308710418130069679630575167407442050924107439671035376000387660480541169063245429464599619499615473860384861881206448812568970947265625 : Int) = (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 1158883752505 * 5867843055214148030681134232455920464306751917160797094241011996557839372584707274854607994683047560851923637453222468304985812216187988525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) = N3.frac (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289) (6800147978936975776162308710418130069679630575167407442050924107439671035376000387660480541169063245429464599619499615473860384861881206448812568970947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1158883752505 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (59372124729 : Int) * (59372124729 : Int) * (1343011551820070093775025 : Int) = (3525049194835933323441 : Int) * 1158883752505 * 1158883752505 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) = N3.frac (3525049194835933323441) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082F04LogY ^ 2) = (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogY) := pow_two q11EdgeS005G004082F04LogY
  have hBridge38 : (q11EdgeS005G004082F04LogY ^ 2) = N3.frac (3525049194835933323441) (1343011551820070093775025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1343011551820070093775025 - (3525049194835933323441 : Int) * 1) * (1343011551820070093775025 : Int) = (1339486502625234160451584 : Int) * 1 * 1343011551820070093775025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2)) = N3.frac (1339486502625234160451584) (1343011551820070093775025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6800147978936975776162308710418130069679630575167407442050924107439671035376000387660480541169063245429464599619499615473860384861881206448812568970947265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1343011551820070093775025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6782299393699245460641869207193001387645594300726291616553617063531908982188618141287221254525005752382772584398338951898132503298746780253736140800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1339486502625234160451584 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 1343011551820070093775025 * (6782299393699245460641869207193001387645594300726291616553617063531908982188618141287221254525005752382772584398338951898132503298746780253736140800000000000 : Int) = (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 6800147978936975776162308710418130069679630575167407442050924107439671035376000387660480541169063245429464599619499615473860384861881206448812568970947265625 * (1339486502625234160451584 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))) = N3.frac (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289) (6782299393699245460641869207193001387645594300726291616553617063531908982188618141287221254525005752382772584398338951898132503298746780253736140800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6782299393699245460641869207193001387645594300726291616553617063531908982188618141287221254525005752382772584398338951898132503298746780253736140800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * (3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 : Int) = (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 1 * 6782299393699245460641869207193001387645594300726291616553617063531908982188618141287221254525005752382772584398338951898132503298746780253736140800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2)))) = N3.frac (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289) (3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G004082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G004082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G004082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1218255877235 : Int) * 549755813888 - (609127938617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1218255877234 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (609127938617 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1218255877234 : Int) = (1 : Int) * 1099511627776 * (609127938617 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) / q11EdgeS005G004082F04LogDown) = N3.frac (1) (1218255877234) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((39983651671718895488265328018324186585171239316248178082528326335764478383194984408762999822335471371489551431879106684642013405003256 : Int) * 3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 - (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125) * (23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000 : Int) = (2434434624542560135773539702987018564760808841529272859701891102460021676631807751738464947527170259451637042410617440229379723126345740753919457332745003409 : Int) * 389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 * 3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) = N3.frac (2434434624542560135773539702987018564760808841529272859701891102460021676631807751738464947527170259451637042410617440229379723126345740753919457332745003409) (23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2434434624542560135773539702987018564760808841529272859701891102460021676631807751738464947527170259451637042410617440229379723126345740753919457332745003409 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000) * (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Int) = (165437967612350749494418910133531586228082249744697630263586274878416948771811715834941162822912527525624693851734017690317791949002492589545101511488740885143165749 : Int) * 23738047877947359112246542225175504856759580052542020657937659722361681437660163494505274390837520133339704045394186331643463761545613730888076492800000000000 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogK : Rat) * L2.lo)) = N3.frac (165437967612350749494418910133531586228082249744697630263586274878416948771811715834941162822912527525624693851734017690317791949002492589545101511488740885143165749) (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((39983651671718895488265328018324186585171239316248178082528326335764478383194984408762999822335471371489551431879106684642013405003256 : Int) * 3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 + (113913103698329143610954952929897219861396939635166466154567719143059462339822543967417055617122922801019221180731568461341088399237594547289 : Int) * 389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125) * (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) = (486886924908512346111398295919005823626029972018070183851809198958109568115975150914187541008557160658083136426307330899695250673660839905831409331813733091 : Int) * 389878548452201210423119060724764350726365089726934928969869433983719850726877682160075349904255634506427202594995388932686698095703125 * 3391149696849622730320934603596500693822797150363145808276808531765954491094309070643610627262502876191386292199169475949066251649373390126868070400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) = N3.frac (486886924908512346111398295919005823626029972018070183851809198958109568115975150914187541008557160658083136426307330899695250673660839905831409331813733091) (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1218255877234 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((486886924908512346111398295919005823626029972018070183851809198958109568115975150914187541008557160658083136426307330899695250673660839905831409331813733091 : Int) * 1218255877234 + (1 : Int) * 4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000) * (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) = (486886924912409400633613058084484015772943952396080742467857585495408587027044492599244568436792346146919871684905344425688609867811681421433493171813733091 : Int) * 4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 * 1218255877234 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) / q11EdgeS005G004082F04LogDown)) = N3.frac (486886924912409400633613058084484015772943952396080742467857585495408587027044492599244568436792346146919871684905344425688609867811681421433493171813733091) (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((486886924912409400633613058084484015772943952396080742467857585495408587027044492599244568436792346146919871684905344425688609867811681421433493171813733091 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000) * (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Int) = (165437967612388809782530659795299434489146983400121474749760483326228924087813870151092659506203723402100257695421706914079045555329999616911244728938060671667463371 : Int) * 4747609575589471822449308445035100971351916010508404131587531944472336287532032698901054878167504026667940809078837266328692752309122746177615298560000000000 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) / q11EdgeS005G004082F04LogDown)) + ((q11EdgeS005G004082F04LogK : Rat) * L2.hi)) = N3.frac (165437967612388809782530659795299434489146983400121474749760483326228924087813870151092659506203723402100257695421706914079045555329999616911244728938060671667463371) (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3923376371989 : Int) * 46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 ≤ (165437967612350749494418910133531586228082249744697630263586274878416948771811715834941162822912527525624693851734017690317791949002492589545101511488740885143165749 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (165437967612350749494418910133531586228082249744697630263586274878416948771811715834941162822912527525624693851734017690317791949002492589545101511488740885143165749 : Int) * 1099511627776 < ((3923376371989 : Int)+1) * 46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogK : Rat) * L2.lo))) = N3.frac (3923376371989) 1099511627776 := root129_rdn_cert (3923376371989 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3923376371991 : Int)-1) * 46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 < (165437967612388809782530659795299434489146983400121474749760483326228924087813870151092659506203723402100257695421706914079045555329999616911244728938060671667463371 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (165437967612388809782530659795299434489146983400121474749760483326228924087813870151092659506203723402100257695421706914079045555329999616911244728938060671667463371 : Int) * 1099511627776 ≤ (3923376371991 : Int) * 46363374761615935766106527783545907923358554790121134097534491645237659057930006825205614044604531510429109463660520178991140159268776818140774400000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) / q11EdgeS005G004082F04LogDown)) + ((q11EdgeS005G004082F04LogK : Rat) * L2.hi))) = N3.frac (3923376371991) 1099511627776 := root129_rup_cert (3923376371991 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082F04LogPositive.lo = N3.frac (3923376371989) (1099511627776) := by simp only [q11EdgeS005G004082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082F04LogPositive.hi = N3.frac (3923376371991) (1099511627776) := by simp only [q11EdgeS005G004082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3923376371989 : Int) * 1099511627776 = (3923376371989 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogK : Rat) * L2.lo))) = q11EdgeS005G004082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3923376371991 : Int) * 1099511627776 = (3923376371991 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F04LogY * q11EdgeS005G004082F04LogP6) / ((1 : Rat) - (q11EdgeS005G004082F04LogY ^ 2))))) + ((q11EdgeS005G004082F04LogUp - q11EdgeS005G004082F04LogDown) / q11EdgeS005G004082F04LogDown)) + ((q11EdgeS005G004082F04LogK : Rat) * L2.hi))) = q11EdgeS005G004082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082F04LogValue : QI := ⟨((3923376371989 : Rat) / 1099511627776), ((3923376371991 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F04LogValue_exact : logI q11EdgeS005G004082F04LogArgument = q11EdgeS005G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082F04LogArgument q11EdgeS005G004082F04LogK q11EdgeS005G004082F04LogPositive q11EdgeS005G004082F04LogValue q11EdgeS005G004082F04LogK_exact q11EdgeS005G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04LogArgument = N3.frac (10100972319712870943060335132230998240832281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (10100972319712870943060335132230998240832281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F04LogPositive.lo = N3.frac (3923376371989) (1099511627776) := by simp only [q11EdgeS005G004082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082F04LogPositive.hi = N3.frac (3923376371991) (1099511627776) := by simp only [q11EdgeS005G004082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082F04LogValue.lo = N3.frac (3923376371989) (1099511627776) := by simp only [q11EdgeS005G004082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082F04LogValue.hi = N3.frac (3923376371991) (1099511627776) := by simp only [q11EdgeS005G004082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3923376371989 : Int) * 1099511627776 = (3923376371989 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F04LogPositive.lo = q11EdgeS005G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3923376371991 : Int) * 1099511627776 = (3923376371991 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082F04LogPositive.hi = q11EdgeS005G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082F04AtanMagnitude : Rat := ((3120639876546839467909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082F04AtanReduced : Rat := ((602145398237500000000 : Rat) / 3120639876546839467909)
def q11EdgeS005G004082F04AtanRatio : Rat := ((-712058283596839467909 : Rat) / 13084704904424857871636)
def q11EdgeS005G004082F04AtanDown : Rat := ((-59834468427 : Rat) / 1099511627776)
def q11EdgeS005G004082F04AtanUp : Rat := ((-29917234213 : Rat) / 549755813888)
def q11EdgeS005G004082F04AtanIndex : Nat := 1
theorem q11EdgeS005G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082F04AtanArgument = q11EdgeS005G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082F04AtanArgument = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (3120639876546839467909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082F04AtanMagnitude = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3120639876546839467909 : Int) * 602145398237500000000 = (3120639876546839467909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F04AtanArgument = q11EdgeS005G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082F04AtanMagnitude = q11EdgeS005G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G004082F04AtanMagnitude = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (3120639876546839467909 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (3120639876546839467909 : Int) = (602145398237500000000 : Int) * 1 * (3120639876546839467909 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082F04AtanMagnitude) = N3.frac (602145398237500000000) (3120639876546839467909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082F04AtanReduced = N3.frac (602145398237500000000) (3120639876546839467909) := by simp only [q11EdgeS005G004082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 3120639876546839467909 = (602145398237500000000 : Int) * 3120639876546839467909 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082F04AtanMagnitude) = q11EdgeS005G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082F04AtanIndex_exact : atIdx q11EdgeS005G004082F04AtanReduced = q11EdgeS005G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G004082F04AtanReduced = N3.frac (602145398237500000000) (3120639876546839467909) := by simp only [q11EdgeS005G004082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3120639876546839467909 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3120639876546839467909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3120639876546839467909 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (602145398237500000000 : Int) * 8 < (3 : Int) * 3120639876546839467909 := by decide +kernel
  have hBridge25 : q11EdgeS005G004082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G004082F04AtanIndex]
theorem q11EdgeS005G004082F04AtanRatio_exact : (q11EdgeS005G004082F04AtanReduced - (q11EdgeS005G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082F04AtanReduced * ((q11EdgeS005G004082F04AtanIndex : Rat) / 4)) = q11EdgeS005G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G004082F04AtanReduced = N3.frac (602145398237500000000) (3120639876546839467909) := by simp only [q11EdgeS005G004082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G004082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G004082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12482559506187357871636 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 4 - (1 : Int) * 3120639876546839467909) * (12482559506187357871636 : Int) = (-712058283596839467909 : Int) * 3120639876546839467909 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082F04AtanReduced - ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-712058283596839467909) (12482559506187357871636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (1 : Int) * (3120639876546839467909 : Int) = (150536349559375000000 : Int) * 3120639876546839467909 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F04AtanReduced * ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (150536349559375000000) (3120639876546839467909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3120639876546839467909 + (150536349559375000000 : Int) * 1) * (3120639876546839467909 : Int) = (3271176226106214467909 : Int) * 1 * 3120639876546839467909 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082F04AtanReduced * ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3271176226106214467909) (3120639876546839467909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12482559506187357871636 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3120639876546839467909 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13084704904424857871636 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3271176226106214467909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-712058283596839467909 : Int) * 3120639876546839467909 * (13084704904424857871636 : Int) = (-712058283596839467909 : Int) * 12482559506187357871636 * (3271176226106214467909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082F04AtanReduced - ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F04AtanReduced * ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-712058283596839467909) (13084704904424857871636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082F04AtanRatio = N3.frac (-712058283596839467909) (13084704904424857871636) := by simp only [q11EdgeS005G004082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (13084704904424857871636 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13084704904424857871636 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-712058283596839467909 : Int) * 13084704904424857871636 = (-712058283596839467909 : Int) * 13084704904424857871636 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082F04AtanReduced - ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F04AtanReduced * ((q11EdgeS005G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082F04AtanDown_exact : rdn q11EdgeS005G004082F04AtanRatio = q11EdgeS005G004082F04AtanDown := by
  have hBridge1 : q11EdgeS005G004082F04AtanRatio = N3.frac (-712058283596839467909) (13084704904424857871636) := by simp only [q11EdgeS005G004082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13084704904424857871636 : Nat) := by decide +kernel
  have hInt3 : (-59834468427 : Int) * 13084704904424857871636 ≤ (-712058283596839467909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-712058283596839467909 : Int) * 1099511627776 < ((-59834468427 : Int)+1) * 13084704904424857871636 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082F04AtanRatio) = N3.frac (-59834468427) 1099511627776 := root129_rdn_cert (-59834468427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59834468427 : Int) * 1099511627776 = (-59834468427 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082F04AtanRatio) = q11EdgeS005G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082F04AtanUp_exact : rup q11EdgeS005G004082F04AtanRatio = q11EdgeS005G004082F04AtanUp := by
  have hBridge1 : q11EdgeS005G004082F04AtanRatio = N3.frac (-712058283596839467909) (13084704904424857871636) := by simp only [q11EdgeS005G004082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13084704904424857871636 : Nat) := by decide +kernel
  have hInt3 : ((-59834468426 : Int)-1) * 13084704904424857871636 < (-712058283596839467909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-712058283596839467909 : Int) * 1099511627776 ≤ (-59834468426 : Int) * 13084704904424857871636 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082F04AtanRatio) = N3.frac (-59834468426) 1099511627776 := root129_rup_cert (-59834468426 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F04AtanUp = N3.frac (-29917234213) (549755813888) := by simp only [q11EdgeS005G004082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59834468426 : Int) * 549755813888 = (-29917234213 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082F04AtanRatio) = q11EdgeS005G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082F04AtanH0 : Rat := ((993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G004082F04AtanH1 : Rat := ((820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G004082F04AtanH2 : Rat := ((135760102420639511090673672837760176479854529012765748088955208963167869157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G004082F04AtanH3 : Rat := ((16039577986792914413962209565614410438483944813911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G004082F04AtanH4 : Rat := ((13265962543253445983078975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F04AtanP1 : Rat := ((3580163611941659854329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082F04AtanP2 : Rat := ((12817571488271152010703216525292913500040241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082F04AtanP3 : Rat := ((45889003035769284230266095058959356351073788334374141875698053289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082F04AtanP4 : Rat := ((164290138856941554706680361341878155102223451938526347708402389590870874264308619338081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082F04AtanP5 : Rat := ((588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082F04AtanP6 : Rat := ((2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082F04AtanH6_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 6 0 = q11EdgeS005G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082F04AtanH5_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 5 1 = q11EdgeS005G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3580163611941659854329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH6)) = q11EdgeS005G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 5 0 q11EdgeS005G004082F04AtanH6 q11EdgeS005G004082F04AtanH5 q11EdgeS005G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ea3c0694ff29df9 : q11EdgeS005G004082F04AtanH4 = N3.frac (13265962543253445983078975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanH4_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 4 2 = q11EdgeS005G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH4 = N3.frac (13265962543253445983078975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ea3c0694ff29df9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3580163611941659854329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3580163611941659854329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH5) = N3.frac (-3580163611941659854329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3580163611941659854329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265962543253445983078975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH5)) = N3.frac (13265962543253445983078975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265962543253445983078975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265962543253445983078975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH5)) = q11EdgeS005G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 4 1 q11EdgeS005G004082F04AtanH5 q11EdgeS005G004082F04AtanH4 q11EdgeS005G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eef506d734adf709 : q11EdgeS005G004082F04AtanH3 = N3.frac (16039577986792914413962209565614410438483944813911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanH3_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 3 3 = q11EdgeS005G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH3 = N3.frac (16039577986792914413962209565614410438483944813911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eef506d734adf709
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH4 = N3.frac (13265962543253445983078975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ea3c0694ff29df9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3580163611941659854329 : Int) * (13265962543253445983078975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5277146263859669468331942037814682533044736975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH4) = N3.frac (-5277146263859669468331942037814682533044736975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5277146263859669468331942037814682533044736975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039577986792914413962209565614410438483944813911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH4)) = N3.frac (16039577986792914413962209565614410438483944813911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039577986792914413962209565614410438483944813911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039577986792914413962209565614410438483944813911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH4)) = q11EdgeS005G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 3 2 q11EdgeS005G004082F04AtanH4 q11EdgeS005G004082F04AtanH3 q11EdgeS005G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2714926b754519b1 : q11EdgeS005G004082F04AtanH2 = N3.frac (135760102420639511090673672837760176479854529012765748088955208963167869157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanH2_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 2 4 = q11EdgeS005G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH2 = N3.frac (135760102420639511090673672837760176479854529012765748088955208963167869157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2714926b754519b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH3 = N3.frac (16039577986792914413962209565614410438483944813911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eef506d734adf709
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3580163611941659854329 : Int) * (16039577986792914413962209565614410438483944813911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-57424313459216457448046943888909847772346209331382337281693707272770719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH3) = N3.frac (-57424313459216457448046943888909847772346209331382337281693707272770719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-57424313459216457448046943888909847772346209331382337281693707272770719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135760102420639511090673672837760176479854529012765748088955208963167869157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH3)) = N3.frac (135760102420639511090673672837760176479854529012765748088955208963167869157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135760102420639511090673672837760176479854529012765748088955208963167869157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135760102420639511090673672837760176479854529012765748088955208963167869157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH3)) = q11EdgeS005G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 2 3 q11EdgeS005G004082F04AtanH3 q11EdgeS005G004082F04AtanH2 q11EdgeS005G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3164ad8022df0cb4 : q11EdgeS005G004082F04AtanH1 = N3.frac (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanH1_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 1 5 = q11EdgeS005G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH1 = N3.frac (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3164ad8022df0cb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH2 = N3.frac (135760102420639511090673672837760176479854529012765748088955208963167869157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2714926b754519b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3580163611941659854329 : Int) * (135760102420639511090673672837760176479854529012765748088955208963167869157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-486043378639846431224770327266133641252993911179704833568542128665680916646363056723753952030653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH2) = N3.frac (-486043378639846431224770327266133641252993911179704833568542128665680916646363056723753952030653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-486043378639846431224770327266133641252993911179704833568542128665680916646363056723753952030653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH2)) = N3.frac (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH2)) = q11EdgeS005G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 1 4 q11EdgeS005G004082F04AtanH2 q11EdgeS005G004082F04AtanH1 q11EdgeS005G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2eace3f5aec07be4 : q11EdgeS005G004082F04AtanH0 = N3.frac (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanH0_exact : hsum (-q11EdgeS005G004082F04AtanDown ^ 2) 0 6 = q11EdgeS005G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge8 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (-3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F04AtanH0 = N3.frac (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eace3f5aec07be4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F04AtanH1 = N3.frac (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3164ad8022df0cb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3580163611941659854329 : Int) * (820896878693630842428409045893479163198282259373772201928905392625557551675607522588669141614489801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-979648378085141331579746713877433432345499995728378058418047474057097173309822401214357417103408312249836449628438732843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH1) = N3.frac (-979648378085141331579746713877433432345499995728378058418047474057097173309822401214357417103408312249836449628438732843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-979648378085141331579746713877433432345499995728378058418047474057097173309822401214357417103408312249836449628438732843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH1)) = N3.frac (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F04AtanDown ^ 2)) * q11EdgeS005G004082F04AtanH1)) = q11EdgeS005G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F04AtanDown ^ 2) 0 5 q11EdgeS005G004082F04AtanH1 q11EdgeS005G004082F04AtanH0 q11EdgeS005G004082F04AtanH1_exact hBridge33
theorem q11EdgeS005G004082F04AtanP0_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf3c00f67c1738b6 : q11EdgeS005G004082F04AtanP1 = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP1_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP1 = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf3c00f67c1738b6
  have hBridge2 : q11EdgeS005G004082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP0 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3580163611941659854329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3580163611941659854329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP0 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 0 q11EdgeS005G004082F04AtanP0 q11EdgeS005G004082F04AtanP1 q11EdgeS005G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72b5183aed70174f : q11EdgeS005G004082F04AtanP2 = N3.frac (12817571488271152010703216525292913500040241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP2_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP2 = N3.frac (12817571488271152010703216525292913500040241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b5183aed70174f
  have hBridge2 : q11EdgeS005G004082F04AtanP1 = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf3c00f67c1738b6
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3580163611941659854329 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12817571488271152010703216525292913500040241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP1 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (12817571488271152010703216525292913500040241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12817571488271152010703216525292913500040241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12817571488271152010703216525292913500040241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP1 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 1 q11EdgeS005G004082F04AtanP1 q11EdgeS005G004082F04AtanP2 q11EdgeS005G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e0ae451376fd090 : q11EdgeS005G004082F04AtanP3 = N3.frac (45889003035769284230266095058959356351073788334374141875698053289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP3_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP3 = N3.frac (45889003035769284230266095058959356351073788334374141875698053289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e0ae451376fd090
  have hBridge2 : q11EdgeS005G004082F04AtanP2 = N3.frac (12817571488271152010703216525292913500040241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b5183aed70174f
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12817571488271152010703216525292913500040241 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45889003035769284230266095058959356351073788334374141875698053289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP2 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (45889003035769284230266095058959356351073788334374141875698053289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45889003035769284230266095058959356351073788334374141875698053289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45889003035769284230266095058959356351073788334374141875698053289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP2 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 2 q11EdgeS005G004082F04AtanP2 q11EdgeS005G004082F04AtanP3 q11EdgeS005G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_11413f5641c843e2 : q11EdgeS005G004082F04AtanP4 = N3.frac (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP4_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP4 = N3.frac (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11413f5641c843e2
  have hBridge2 : q11EdgeS005G004082F04AtanP3 = N3.frac (45889003035769284230266095058959356351073788334374141875698053289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e0ae451376fd090
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45889003035769284230266095058959356351073788334374141875698053289 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP3 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP3 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 3 q11EdgeS005G004082F04AtanP3 q11EdgeS005G004082F04AtanP4 q11EdgeS005G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2b0dceb3b038c97 : q11EdgeS005G004082F04AtanP5 = N3.frac (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP5_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP5 = N3.frac (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b0dceb3b038c97
  have hBridge2 : q11EdgeS005G004082F04AtanP4 = N3.frac (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11413f5641c843e2
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164290138856941554706680361341878155102223451938526347708402389590870874264308619338081 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP4 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP4 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 4 q11EdgeS005G004082F04AtanP4 q11EdgeS005G004082F04AtanP5 q11EdgeS005G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a029bd43b59efb8e : q11EdgeS005G004082F04AtanP6 = N3.frac (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanP6_exact : (q11EdgeS005G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G004082F04AtanP6 = N3.frac (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a029bd43b59efb8e
  have hBridge2 : q11EdgeS005G004082F04AtanP5 = N3.frac (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b0dceb3b038c97
  have hBridge3 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59834468427 : Int) * (-59834468427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3580163611941659854329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F04AtanDown ^ 2) = (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanDown) := pow_two q11EdgeS005G004082F04AtanDown
  have hBridge10 : (q11EdgeS005G004082F04AtanDown ^ 2) = N3.frac (3580163611941659854329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588185576936464717138341575260082714677152454321946442886795727404703678992289088395826232300287466862402649 : Int) * (3580163611941659854329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F04AtanP5 * (q11EdgeS005G004082F04AtanDown ^ 2)) = N3.frac (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F04AtanP5 * (q11EdgeS005G004082F04AtanDown ^ 2)) = q11EdgeS005G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F04AtanDown ^ 2) 5 q11EdgeS005G004082F04AtanP5 q11EdgeS005G004082F04AtanP6 q11EdgeS005G004082F04AtanP5_exact hBridge19
def q11EdgeS005G004082F04AtanSeries : QI := ⟨((-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787 : Rat) / (5005 * 2 ^ 520)), ((-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G004082F04AtanShifted : QI := ⟨((312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461 : Rat) / (477313995361328125 * 2 ^ 520)), ((312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G004082F04AtanPositive : QI := ⟨((2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G004082F04AtanValue : QI := ⟨((1517527445235 : Rat) / 1099511627776), ((1517527445237 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc501eb6b9ad6b2d : q11EdgeS005G004082F04AtanSeries.lo = N3.frac (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7153e39275dda739 : q11EdgeS005G004082F04AtanSeries.hi = N3.frac (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanSeries_exact : atser q11EdgeS005G004082F04AtanRatio = q11EdgeS005G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082F04AtanRatio q11EdgeS005G004082F04AtanDown q11EdgeS005G004082F04AtanUp q11EdgeS005G004082F04AtanH0 q11EdgeS005G004082F04AtanP6 q11EdgeS005G004082F04AtanSeries
    q11EdgeS005G004082F04AtanDown_exact q11EdgeS005G004082F04AtanUp_exact q11EdgeS005G004082F04AtanH0_exact q11EdgeS005G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04AtanDown = N3.frac (-59834468427) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F04AtanUp = N3.frac (-29917234213) (549755813888) := by simp only [q11EdgeS005G004082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F04AtanH0 = N3.frac (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eace3f5aec07be4
  have hBridge7 : q11EdgeS005G004082F04AtanP6 = N3.frac (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a029bd43b59efb8e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-59834468427 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-59834468427 : Int) * (993186554685374665685949134507282138184591230243522674381385804794092237303174037531199103595749656790572884759879346216917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-59426789548442959352651603786203949298786975063907144981531630693458097209042558575546645791550585010631619424407310217545522129779559 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) = N3.frac (-59426789548442959352651603786203949298786975063907144981531630693458097209042558575546645791550585010631619424407310217545522129779559) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082F04AtanDown) = N3.frac (59834468427) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59834468427) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59834468427 : Int) * (2105800599616842583980508748263304913437290709454150583915524769521115364671511403456388761653791947899627918610280032144283717521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) = N3.frac (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat)) = N3.frac (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-59426789548442959352651603786203949298786975063907144981531630693458097209042558575546645791550585010631619424407310217545522129779559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) - (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat))) = N3.frac (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-59426789548442959352651603786203949298786975063907144981531630693458097209042558575546645791550585010631619424407310217545522129779559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (125999459491331635888610846681358008925737538999254803517397080857047629197262140296481752030611442611427115661134526300965689204540461209467 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-933953543404927236025415066092583724589943545449741168430400226183874835992354549611296365542127472783010898050256655839350216063936560188886580466977620488197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) + (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat))) = N3.frac (-933953543404927236025415066092583724589943545449741168430400226183874835992354549611296365542127472783010898050256655839350216063936560188886580466977620488197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-29917234213 : Int) * 1099511627776 - (-59834468427 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082F04AtanUp - q11EdgeS005G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-933953543404927236025415066092583724589943545449741168430400226183874835992354549611296365542127472783010898050256655839350216063936560188886580466977620488197 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) + (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F04AtanUp - q11EdgeS005G004082F04AtanDown)) = N3.frac (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082F04AtanSeries.lo = N3.frac (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc501eb6b9ad6b2d
  have hBridge53 : q11EdgeS005G004082F04AtanSeries.hi = N3.frac (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7153e39275dda739
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) - (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat))) = q11EdgeS005G004082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082F04AtanDown * q11EdgeS005G004082F04AtanH0) + (((-q11EdgeS005G004082F04AtanDown) * q11EdgeS005G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F04AtanUp - q11EdgeS005G004082F04AtanDown)) = q11EdgeS005G004082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4f56f71d21022fa4 : q11EdgeS005G004082F04AtanShifted.lo = N3.frac (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b0c3c8a93977310 : q11EdgeS005G004082F04AtanShifted.hi = N3.frac (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanShifted_exact : atanS q11EdgeS005G004082F04AtanReduced = q11EdgeS005G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082F04AtanReduced q11EdgeS005G004082F04AtanRatio q11EdgeS005G004082F04AtanIndex q11EdgeS005G004082F04AtanSeries q11EdgeS005G004082F04AtanShifted
    q11EdgeS005G004082F04AtanIndex_exact q11EdgeS005G004082F04AtanRatio_exact q11EdgeS005G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F04AtanSeries.lo = N3.frac (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc501eb6b9ad6b2d
  have hBridge9 : q11EdgeS005G004082F04AtanSeries.hi = N3.frac (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7153e39275dda739
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-933953543404927333044998874417943358820295490095408041248305255610073544388106809537970847433975501073959961621067466638229275137521811932467267963132751777787 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G004082F04AtanSeries.lo) = N3.frac (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-933953543389302884531083524974518830454828748089469434726362045573824755409429564058503438613425340737178120734601722049087575916344843070611742599019638157317 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G004082F04AtanSeries.hi) = N3.frac (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082F04AtanShifted.lo = N3.frac (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f56f71d21022fa4
  have hBridge21 : q11EdgeS005G004082F04AtanShifted.hi = N3.frac (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b0c3c8a93977310
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G004082F04AtanSeries.lo) = q11EdgeS005G004082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G004082F04AtanSeries.hi) = q11EdgeS005G004082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d1f13eea8a9f2d28 : q11EdgeS005G004082F04AtanPositive.lo = N3.frac (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_794aff7a32adbc3e : q11EdgeS005G004082F04AtanPositive.hi = N3.frac (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F04AtanPositive_exact : atanP q11EdgeS005G004082F04AtanMagnitude = q11EdgeS005G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082F04AtanMagnitude q11EdgeS005G004082F04AtanReduced q11EdgeS005G004082F04AtanShifted q11EdgeS005G004082F04AtanPositive
    q11EdgeS005G004082F04AtanReduced_exact q11EdgeS005G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04AtanMagnitude = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (3120639876546839467909 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082F04AtanShifted.lo = N3.frac (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f56f71d21022fa4
  have hBridge24 : q11EdgeS005G004082F04AtanShifted.hi = N3.frac (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b0c3c8a93977310
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (312287632230023381755077133673831354225963856812952735687657871941345203623804927810146791929194385188537023134978172926652988423051406224090870429714716596225782381783736587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F04AtanShifted.hi) = N3.frac (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (312287632228533318226227182718213618364285623141255025691017024381085762958302710031684281586266888385476944334016075316484238875122469212721992931655282141999104199983177461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F04AtanShifted.lo) = N3.frac (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082F04AtanPositive.lo = N3.frac (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f13eea8a9f2d28
  have hBridge46 : q11EdgeS005G004082F04AtanPositive.hi = N3.frac (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_794aff7a32adbc3e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F04AtanShifted.hi) = q11EdgeS005G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F04AtanShifted.lo) = q11EdgeS005G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082F04AtanValue_exact : atanI q11EdgeS005G004082F04AtanArgument = q11EdgeS005G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082F04AtanArgument q11EdgeS005G004082F04AtanMagnitude q11EdgeS005G004082F04AtanPositive q11EdgeS005G004082F04AtanValue
    q11EdgeS005G004082F04AtanMagnitude_exact q11EdgeS005G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04AtanArgument = N3.frac (3120639876546839467909) (602145398237500000000) := by simp only [q11EdgeS005G004082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (3120639876546839467909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F04AtanPositive.lo = N3.frac (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f13eea8a9f2d28
  have hBridge10 : q11EdgeS005G004082F04AtanPositive.hi = N3.frac (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_794aff7a32adbc3e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1517527445235 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139191664426537170583370847257724570773089240518384651055161273202790571402091705502712826394662270830529522318252496767930232309418175972027775657056439830328577462766665728 rfl
  have hInt13 : (2261198254265587388241919380533435140988417566957261326299873497688945591285606366924142757815237542754427068642561059785594702183585493265587326456798054975272542032899153653 : Int) * 1099511627776 < ((1517527445235 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1499140334825481835358230596004488804911340103526169276081226056529324393698447909216363854814452759823489263087591318772183004591797463251163152401426248169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G004082F04AtanPositive.lo) = N3.frac (1517527445235) 1099511627776 := root129_rdn_cert (1517527445235 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1517527445237 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139201850276803893786272051271653970992837877749130147792346897936020460805812229031402840645890034125166491162591649805935490388432601269203493536721890179257458715938258943 rfl
  have hInt17 : (2261198254267077451778960991485312971879803807845270103174936491969427801586790521351265842983667737631082530849568732549033545658543649354656770139363567625615174854992126219 : Int) * 1099511627776 ≤ (1517527445237 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1499130148975215112155329391990559404691591466295423779344040431796094504294727385687673840563224996528852294243252165734177746512783037953987434521760797820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G004082F04AtanPositive.hi) = N3.frac (1517527445237) 1099511627776 := root129_rup_cert (1517527445237 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082F04AtanValue.lo = N3.frac (1517527445235) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082F04AtanValue.hi = N3.frac (1517527445237) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1517527445235 : Int) * 1099511627776 = (1517527445235 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082F04AtanPositive.lo) = q11EdgeS005G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1517527445237 : Int) * 1099511627776 = (1517527445237 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082F04AtanPositive.hi) = q11EdgeS005G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082F04 : EV := ⟨⟨((211025758381 : Rat) / 34359738368), ((6752824268201 : Rat) / 1099511627776)⟩, ⟨((3923376371989 : Rat) / 2199023255552), ((3923376371991 : Rat) / 2199023255552)⟩, ⟨((1517527445235 : Rat) / 1099511627776), ((1517527445237 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082F04AtU_exact : edge q11EdgeS005G004082F04U q11EdgeS005G004082Y = q11EdgeS005G004082F04 := by
  refine q11Edge082_exact q11EdgeS005G004082F04U q11EdgeS005G004082Y q11EdgeS005G004082F04LogArgument q11EdgeS005G004082F04AtanArgument q11EdgeS005G004082F04LogValue q11EdgeS005G004082F04AtanValue q11EdgeS005G004082F04
    q11EdgeS005G004082F04LogArgument_exact q11EdgeS005G004082F04AtanArgument_exact q11EdgeS005G004082F04LogValue_exact q11EdgeS005G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F04U = N3.frac (3120639876546839467909) (533749224457869205000) := by simp only [q11EdgeS005G004082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (3120639876546839467909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082F04LogValue.lo = N3.frac (3923376371989) (1099511627776) := by simp only [q11EdgeS005G004082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082F04LogValue.hi = N3.frac (3923376371991) (1099511627776) := by simp only [q11EdgeS005G004082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3923376371989 : Int) * (2199023255552 : Int) = (3923376371989 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) = N3.frac (3923376371989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3923376371991 : Int) * (2199023255552 : Int) = (3923376371991 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) = N3.frac (3923376371991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082F04AtanValue.lo = N3.frac (1517527445235) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082F04AtanValue.hi = N3.frac (1517527445237) (1099511627776) := by simp only [q11EdgeS005G004082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3923376371989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1724353116437 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (1724353116437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3120639876546839467909 : Int) * (1724353116437 : Int) * (1173726957215698721444106076160000 : Int) = (5381085096401117582491635001920233 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (5381085096401117582491635001920233) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (1517527445235 : Int) * (3667896741299058504512831488 : Int) = (5711076049046031542333203125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.lo) = N3.frac (5711076049046031542333203125) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5381085096401117582491635001920233 : Int) * 3667896741299058504512831488 + (5711076049046031542333203125 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (7208629432095847676038260001920233 : Int) * 1173726957215698721444106076160000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.lo)) = N3.frac (7208629432095847676038260001920233) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3923376371991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1724353116439 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (1724353116439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3120639876546839467909 : Int) * (1724353116439 : Int) * (1173726957215698721444106076160000 : Int) = (5381085096407358862244728680856051 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (5381085096407358862244728680856051) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (1517527445237 : Int) * (3667896741299058504512831488 : Int) = (5711076049053558359811171875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.hi) = N3.frac (5711076049053558359811171875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5381085096407358862244728680856051 : Int) * 3667896741299058504512831488 + (5711076049053558359811171875 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (7208629432104497537384303680856051 : Int) * 1173726957215698721444106076160000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.hi)) = N3.frac (7208629432104497537384303680856051) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt79 : (6752824268192 : Int) * 1173726957215698721444106076160000 ≤ (7208629432095847676038260001920233 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7208629432095847676038260001920233 : Int) * 1099511627776 < ((6752824268192 : Int)+1) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.lo))) = N3.frac (6752824268192) 1099511627776 := root129_rdn_cert (6752824268192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt83 : ((6752824268201 : Int)-1) * 1173726957215698721444106076160000 < (7208629432104497537384303680856051 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7208629432104497537384303680856051 : Int) * 1099511627776 ≤ (6752824268201 : Int) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.hi))) = N3.frac (6752824268201) 1099511627776 := root129_rup_cert (6752824268201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082F04.g.lo = N3.frac (211025758381) (34359738368) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6752824268192 : Int) * 34359738368 = (211025758381 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.lo))) = q11EdgeS005G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082F04.g.hi = N3.frac (6752824268201) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6752824268201 : Int) * 1099511627776 = (6752824268201 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F04AtanValue.hi))) = q11EdgeS005G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082F04.l.lo = N3.frac (3923376371989) (2199023255552) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3923376371989 : Int) * 2199023255552 = (3923376371989 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.lo) = q11EdgeS005G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082F04.l.hi = N3.frac (3923376371991) (2199023255552) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3923376371991 : Int) * 2199023255552 = (3923376371991 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F04LogValue.hi) = q11EdgeS005G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082F04.a.lo = N3.frac (1517527445235) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1517527445235 : Int) * 1099511627776 = (1517527445235 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082F04AtanValue.lo = q11EdgeS005G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082F04.a.hi = N3.frac (1517527445237) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1517527445237 : Int) * 1099511627776 = (1517527445237 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082F04AtanValue.hi = q11EdgeS005G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082F04_exact : edge (q11EdgeS005G004082X + frequencyEdge 4) q11EdgeS005G004082Y = q11EdgeS005G004082F04 := by
  rw [q11EdgeS005G004082F04U_exact]
  exact q11EdgeS005G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
