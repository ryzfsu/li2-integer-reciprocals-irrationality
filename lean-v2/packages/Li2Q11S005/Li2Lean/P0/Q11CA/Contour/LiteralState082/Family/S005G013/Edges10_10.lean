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

def q11EdgeS005G013082F01U : Rat := ((487351883798290017181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082F01LogArgument : Rat := ((292802934465279066834768917676841275186761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082F01AtanArgument : Rat := ((487351883798290017181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082F01U_exact : q11EdgeS005G013082X + frequencyEdge 1 = q11EdgeS005G013082F01U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 2 + (3 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (487351883798290017181 : Int) * 213081574157867845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X + frequencyEdge 1) = N3.frac (487351883798290017181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082F01U = N3.frac (487351883798290017181) (213081574157867845000) := by simp only [q11EdgeS005G013082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (487351883798290017181 : Int) * 213081574157867845000 = (487351883798290017181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X + frequencyEdge 1) = q11EdgeS005G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082F01LogArgument_exact : q11EdgeS005G013082F01U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082F01LogArgument := by
  have hBridge1 : q11EdgeS005G013082F01U = N3.frac (487351883798290017181) (213081574157867845000) := by simp only [q11EdgeS005G013082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487351883798290017181 : Int) * (487351883798290017181 : Int) * (45403757245594933818098316484944025000000 : Int) = (237511858641741975743792355176841275186761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01U * q11EdgeS005G013082F01U) = N3.frac (237511858641741975743792355176841275186761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01U ^ 2) = (q11EdgeS005G013082F01U * q11EdgeS005G013082F01U) := pow_two q11EdgeS005G013082F01U
  have hBridge8 : (q11EdgeS005G013082F01U ^ 2) = N3.frac (237511858641741975743792355176841275186761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((237511858641741975743792355176841275186761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082F01U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082F01LogArgument = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 = (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082F01U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082F01AtanArgument_exact : q11EdgeS005G013082F01U / q11EdgeS005G013082Y = q11EdgeS005G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G013082F01U = N3.frac (487351883798290017181) (213081574157867845000) := by simp only [q11EdgeS005G013082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (487351883798290017181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (487351883798290017181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01U / q11EdgeS005G013082Y) = N3.frac (487351883798290017181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082F01AtanArgument = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (487351883798290017181 : Int) * 235140544831250000000 = (487351883798290017181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F01U / q11EdgeS005G013082Y) = q11EdgeS005G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082F01LogK : Int := 3
def q11EdgeS005G013082F01LogDown : Rat := ((443162981741 : Rat) / 549755813888)
def q11EdgeS005G013082F01LogUp : Rat := ((886325963483 : Rat) / 1099511627776)
def q11EdgeS005G013082F01LogY : Rat := ((-106592832147 : Rat) / 992918795629)
theorem q11EdgeS005G013082F01LogK_exact : logRed q11EdgeS005G013082F01LogArgument = q11EdgeS005G013082F01LogK := by
  have hBridge1 : q11EdgeS005G013082F01LogArgument = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (22602464050636998469007425745477903494841 : Int) * 292802934465279066834768917676841275186761 + (-145760355566489491688346646634347661563875 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082F01LogArgument.num = (292802934465279066834768917676841275186761 : Int) ∧ q11EdgeS005G013082F01LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (22602464050636998469007425745477903494841) (-145760355566489491688346646634347661563875) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 292802934465279066834768917676841275186761 := by decide +kernel
  have hInt6 : (292802934465279066834768917676841275186761 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 292802934465279066834768917676841275186761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (181615028982379735272393265939776100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (292802934465279066834768917676841275186761 : Int) * 1 * (181615028982379735272393265939776100000000 : Int) = (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F01LogArgument / pow2z (2 : Int)) = N3.frac (292802934465279066834768917676841275186761) (181615028982379735272393265939776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (181615028982379735272393265939776100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 181615028982379735272393265939776100000000 < (292802934465279066834768917676841275186761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 135 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 292802934465279066834768917676841275186761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082F01LogArgument (2) he hBridge42
theorem q11EdgeS005G013082F01LogDown_exact : rdn (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK) = q11EdgeS005G013082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogArgument = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (363230057964759470544786531879552200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (292802934465279066834768917676841275186761 : Int) * 1 * (363230057964759470544786531879552200000000 : Int) = (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK) = N3.frac (292802934465279066834768917676841275186761) (363230057964759470544786531879552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (363230057964759470544786531879552200000000 : Nat) := by decide +kernel
  have hInt17 : (886325963482 : Int) * 363230057964759470544786531879552200000000 ≤ (292802934465279066834768917676841275186761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (292802934465279066834768917676841275186761 : Int) * 1099511627776 < ((886325963482 : Int)+1) * 363230057964759470544786531879552200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK)) = N3.frac (886325963482) 1099511627776 := root129_rdn_cert (886325963482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F01LogDown = N3.frac (443162981741) (549755813888) := by simp only [q11EdgeS005G013082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886325963482 : Int) * 549755813888 = (443162981741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK)) = q11EdgeS005G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F01LogUp_exact : rup (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK) = q11EdgeS005G013082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogArgument = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (363230057964759470544786531879552200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (292802934465279066834768917676841275186761 : Int) * 1 * (363230057964759470544786531879552200000000 : Int) = (292802934465279066834768917676841275186761 : Int) * 45403757245594933818098316484944025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK) = N3.frac (292802934465279066834768917676841275186761) (363230057964759470544786531879552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (363230057964759470544786531879552200000000 : Nat) := by decide +kernel
  have hInt17 : ((886325963483 : Int)-1) * 363230057964759470544786531879552200000000 < (292802934465279066834768917676841275186761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (292802934465279066834768917676841275186761 : Int) * 1099511627776 ≤ (886325963483 : Int) * 363230057964759470544786531879552200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK)) = N3.frac (886325963483) 1099511627776 := root129_rup_cert (886325963483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F01LogUp = N3.frac (886325963483) (1099511627776) := by simp only [q11EdgeS005G013082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886325963483 : Int) * 1099511627776 = (886325963483 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082F01LogArgument / pow2z q11EdgeS005G013082F01LogK)) = q11EdgeS005G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F01LogY_exact : logCoordinate q11EdgeS005G013082F01LogDown = q11EdgeS005G013082F01LogY := by
  have hBridge1 : q11EdgeS005G013082F01LogDown = N3.frac (443162981741) (549755813888) := by simp only [q11EdgeS005G013082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((443162981741 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-106592832147 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082F01LogDown - (1 : Rat)) = N3.frac (-106592832147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((443162981741 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (992918795629 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F01LogDown + (1 : Rat)) = N3.frac (992918795629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-106592832147 : Int) * 549755813888 * (992918795629 : Int) = (-106592832147 : Int) * 549755813888 * (992918795629 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082F01LogDown - (1 : Rat)) / (q11EdgeS005G013082F01LogDown + (1 : Rat))) = N3.frac (-106592832147) (992918795629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082F01LogDown = ((q11EdgeS005G013082F01LogDown - (1 : Rat)) / (q11EdgeS005G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082F01LogDown = N3.frac (-106592832147) (992918795629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-106592832147 : Int) * 992918795629 = (-106592832147 : Int) * 992918795629 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082F01LogDown = q11EdgeS005G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082F01LogH0 : Rat := ((359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492 : Rat) / 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385)
def q11EdgeS005G013082F01LogH1 : Rat := ((366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769 : Rat) / 1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955)
def q11EdgeS005G013082F01LogH2 : Rat := ((74398749550671626355013961462037799101134599237158507920756902129213604192 : Rat) / 368929276751360027008110455853660121686868514609610567435642429937184542585)
def q11EdgeS005G013082F01LogH3 : Rat := ((10788461213195653946242359544655229483347268655015 : Rat) / 74842046160282069795917227943372711135501273207837)
def q11EdgeS005G013082F01LogH4 : Rat := ((10947023368632849214228532 : Rat) / 97602885736621043081058459)
def q11EdgeS005G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F01LogP1 : Rat := ((11362031865118516629609 : Rat) / 985887734713343869505641)
def q11EdgeS005G013082F01LogP2 : Rat := ((129095768103968557669313767173063876895492881 : Rat) / 971974625458208698648275687576268975785730820881)
def q11EdgeS005G013082F01LogP3 : Rat := ((1466790230849241380529300553055818755016281863302373767578973313529 : Rat) / 958257861691844225995092093126389926459398739245741733599071246590089721)
def q11EdgeS005G013082F01LogP4 : Rat := ((16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161 : Rat) / 944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161)
def q11EdgeS005G013082F01LogP5 : Rat := ((189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049 : Rat) / 931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201)
def q11EdgeS005G013082F01LogP6 : Rat := ((2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841 : Rat) / 918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841)
theorem q11EdgeS005G013082F01LogH6_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 6 0 = q11EdgeS005G013082F01LogH6 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082F01LogH5_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 5 1 = q11EdgeS005G013082F01LogH5 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 985887734713343869505641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH6)) = q11EdgeS005G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 5 0 q11EdgeS005G013082F01LogH6 q11EdgeS005G013082F01LogH5 q11EdgeS005G013082F01LogH6_exact hBridge32
theorem q11EdgeS005G013082F01LogH4_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 4 2 = q11EdgeS005G013082F01LogH4 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH4 = N3.frac (10947023368632849214228532) (97602885736621043081058459) := by simp only [q11EdgeS005G013082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10844765081846782564562051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (1 : Int) * (10844765081846782564562051 : Int) = (11362031865118516629609 : Int) * 985887734713343869505641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH5) = N3.frac (11362031865118516629609) (10844765081846782564562051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10844765081846782564562051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97602885736621043081058459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10844765081846782564562051 + (11362031865118516629609 : Int) * 9) * (97602885736621043081058459 : Int) = (10947023368632849214228532 : Int) * 9 * 10844765081846782564562051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH5)) = N3.frac (10947023368632849214228532) (97602885736621043081058459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97602885736621043081058459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97602885736621043081058459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10947023368632849214228532 : Int) * 97602885736621043081058459 = (10947023368632849214228532 : Int) * 97602885736621043081058459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH5)) = q11EdgeS005G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 4 1 q11EdgeS005G013082F01LogH5 q11EdgeS005G013082F01LogH4 q11EdgeS005G013082F01LogH5_exact hBridge32
theorem q11EdgeS005G013082F01LogH3_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 3 3 = q11EdgeS005G013082F01LogH3 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH3 = N3.frac (10788461213195653946242359544655229483347268655015) (74842046160282069795917227943372711135501273207837) := by simp only [q11EdgeS005G013082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH4 = N3.frac (10947023368632849214228532) (97602885736621043081058459) := by simp only [q11EdgeS005G013082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97602885736621043081058459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10691720880040295685131032563338958733643039029691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (10947023368632849214228532 : Int) * (10691720880040295685131032563338958733643039029691 : Int) = (13820047593622608730189568759467249957747089332 : Int) * 985887734713343869505641 * 97602885736621043081058459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH4) = N3.frac (13820047593622608730189568759467249957747089332) (10691720880040295685131032563338958733643039029691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10691720880040295685131032563338958733643039029691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74842046160282069795917227943372711135501273207837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10691720880040295685131032563338958733643039029691 + (13820047593622608730189568759467249957747089332 : Int) * 7) * (74842046160282069795917227943372711135501273207837 : Int) = (10788461213195653946242359544655229483347268655015 : Int) * 7 * 10691720880040295685131032563338958733643039029691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH4)) = N3.frac (10788461213195653946242359544655229483347268655015) (74842046160282069795917227943372711135501273207837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74842046160282069795917227943372711135501273207837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74842046160282069795917227943372711135501273207837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10788461213195653946242359544655229483347268655015 : Int) * 74842046160282069795917227943372711135501273207837 = (10788461213195653946242359544655229483347268655015 : Int) * 74842046160282069795917227943372711135501273207837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH4)) = q11EdgeS005G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 3 2 q11EdgeS005G013082F01LogH4 q11EdgeS005G013082F01LogH3 q11EdgeS005G013082F01LogH4_exact hBridge32
theorem q11EdgeS005G013082F01LogH2_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 2 4 = q11EdgeS005G013082F01LogH2 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH2 = N3.frac (74398749550671626355013961462037799101134599237158507920756902129213604192) (368929276751360027008110455853660121686868514609610567435642429937184542585) := by simp only [q11EdgeS005G013082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH3 = N3.frac (10788461213195653946242359544655229483347268655015) (74842046160282069795917227943372711135501273207837) := by simp only [q11EdgeS005G013082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (74842046160282069795917227943372711135501273207837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73785855350272005401622091170732024337373702921922113487128485987436908517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (10788461213195653946242359544655229483347268655015 : Int) * (73785855350272005401622091170732024337373702921922113487128485987436908517 : Int) = (122578840079924190678374058261154952752179263047278886725683228355339135 : Int) * 985887734713343869505641 * 74842046160282069795917227943372711135501273207837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH3) = N3.frac (122578840079924190678374058261154952752179263047278886725683228355339135) (73785855350272005401622091170732024337373702921922113487128485987436908517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73785855350272005401622091170732024337373702921922113487128485987436908517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (368929276751360027008110455853660121686868514609610567435642429937184542585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 73785855350272005401622091170732024337373702921922113487128485987436908517 + (122578840079924190678374058261154952752179263047278886725683228355339135 : Int) * 5) * (368929276751360027008110455853660121686868514609610567435642429937184542585 : Int) = (74398749550671626355013961462037799101134599237158507920756902129213604192 : Int) * 5 * 73785855350272005401622091170732024337373702921922113487128485987436908517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH3)) = N3.frac (74398749550671626355013961462037799101134599237158507920756902129213604192) (368929276751360027008110455853660121686868514609610567435642429937184542585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368929276751360027008110455853660121686868514609610567435642429937184542585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (368929276751360027008110455853660121686868514609610567435642429937184542585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74398749550671626355013961462037799101134599237158507920756902129213604192 : Int) * 368929276751360027008110455853660121686868514609610567435642429937184542585 = (74398749550671626355013961462037799101134599237158507920756902129213604192 : Int) * 368929276751360027008110455853660121686868514609610567435642429937184542585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH3)) = q11EdgeS005G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 2 3 q11EdgeS005G013082F01LogH3 q11EdgeS005G013082F01LogH2 q11EdgeS005G013082F01LogH3_exact hBridge32
theorem q11EdgeS005G013082F01LogH1_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 1 5 = q11EdgeS005G013082F01LogH1 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH1 = N3.frac (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769) (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955) := by simp only [q11EdgeS005G013082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH2 = N3.frac (74398749550671626355013961462037799101134599237158507920756902129213604192) (368929276751360027008110455853660121686868514609610567435642429937184542585) := by simp only [q11EdgeS005G013082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (368929276751360027008110455853660121686868514609610567435642429937184542585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (74398749550671626355013961462037799101134599237158507920756902129213604192 : Int) * (363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985 : Int) = (845320963119702939840912136969458293632179808137026381480939785743678756713579850266467193720928 : Int) * 985887734713343869505641 * 368929276751360027008110455853660121686868514609610567435642429937184542585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH2) = N3.frac (845320963119702939840912136969458293632179808137026381480939785743678756713579850266467193720928) (363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985 + (845320963119702939840912136969458293632179808137026381480939785743678756713579850266467193720928 : Int) * 3) * (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 : Int) = (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769 : Int) * 3 * 363722848925830656296937498047016455350442645447837007247352215438569307429630474880447090662221985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH2)) = N3.frac (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769) (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769 : Int) * 1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 = (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769 : Int) * 1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH2)) = q11EdgeS005G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 1 4 q11EdgeS005G013082F01LogH2 q11EdgeS005G013082F01LogH1 q11EdgeS005G013082F01LogH2_exact hBridge32
theorem q11EdgeS005G013082F01LogH0_exact : hsum (q11EdgeS005G013082F01LogY ^ 2) 0 6 = q11EdgeS005G013082F01LogH0 := by
  have hBridge1 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge8 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F01LogH0 = N3.frac (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492) (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385) := by simp only [q11EdgeS005G013082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F01LogH1 = N3.frac (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769) (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955) := by simp only [q11EdgeS005G013082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11362031865118516629609 : Int) * (366258811815189765116460234457924830231339184872248086391795034795800343699771214431246492243384769 : Int) * (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) = (1387148096908210787405339966089556049739872772046966847908800087445574226230097222620183726085867078983684636382681675107 : Int) * 985887734713343869505641 * 1091168546777491968890812494141049366051327936343511021742056646315707922288891424641341271986665955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH1) = N3.frac (1387148096908210787405339966089556049739872772046966847908800087445574226230097222620183726085867078983684636382681675107) (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 + (1387148096908210787405339966089556049739872772046966847908800087445574226230097222620183726085867078983684636382681675107 : Int) * 1) * (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) = (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492 : Int) * 1 * 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH1)) = N3.frac (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492) (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492 : Int) * 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 = (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492 : Int) * 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F01LogY ^ 2) * q11EdgeS005G013082F01LogH1)) = q11EdgeS005G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 0 5 q11EdgeS005G013082F01LogH1 q11EdgeS005G013082F01LogH0 q11EdgeS005G013082F01LogH1_exact hBridge32
theorem q11EdgeS005G013082F01LogP0_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F01LogP0 := by
  have hBridge1 : q11EdgeS005G013082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F01LogP1_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F01LogP1 := by
  have hBridge1 : q11EdgeS005G013082F01LogP1 = N3.frac (11362031865118516629609) (985887734713343869505641) := by simp only [q11EdgeS005G013082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (11362031865118516629609 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 1 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP0 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11362031865118516629609 : Int) * 985887734713343869505641 = (11362031865118516629609 : Int) * 985887734713343869505641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP0 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 0 q11EdgeS005G013082F01LogP0 q11EdgeS005G013082F01LogP1 q11EdgeS005G013082F01LogP0_exact hBridge19
theorem q11EdgeS005G013082F01LogP2_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F01LogP2 := by
  have hBridge1 : q11EdgeS005G013082F01LogP2 = N3.frac (129095768103968557669313767173063876895492881) (971974625458208698648275687576268975785730820881) := by simp only [q11EdgeS005G013082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP1 = N3.frac (11362031865118516629609) (985887734713343869505641) := by simp only [q11EdgeS005G013082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (971974625458208698648275687576268975785730820881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11362031865118516629609 : Int) * (11362031865118516629609 : Int) * (971974625458208698648275687576268975785730820881 : Int) = (129095768103968557669313767173063876895492881 : Int) * 985887734713343869505641 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP1 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (129095768103968557669313767173063876895492881) (971974625458208698648275687576268975785730820881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971974625458208698648275687576268975785730820881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (971974625458208698648275687576268975785730820881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129095768103968557669313767173063876895492881 : Int) * 971974625458208698648275687576268975785730820881 = (129095768103968557669313767173063876895492881 : Int) * 971974625458208698648275687576268975785730820881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP1 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 1 q11EdgeS005G013082F01LogP1 q11EdgeS005G013082F01LogP2 q11EdgeS005G013082F01LogP1_exact hBridge19
theorem q11EdgeS005G013082F01LogP3_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F01LogP3 := by
  have hBridge1 : q11EdgeS005G013082F01LogP3 = N3.frac (1466790230849241380529300553055818755016281863302373767578973313529) (958257861691844225995092093126389926459398739245741733599071246590089721) := by simp only [q11EdgeS005G013082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP2 = N3.frac (129095768103968557669313767173063876895492881) (971974625458208698648275687576268975785730820881) := by simp only [q11EdgeS005G013082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (971974625458208698648275687576268975785730820881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (958257861691844225995092093126389926459398739245741733599071246590089721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129095768103968557669313767173063876895492881 : Int) * (11362031865118516629609 : Int) * (958257861691844225995092093126389926459398739245741733599071246590089721 : Int) = (1466790230849241380529300553055818755016281863302373767578973313529 : Int) * 971974625458208698648275687576268975785730820881 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP2 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (1466790230849241380529300553055818755016281863302373767578973313529) (958257861691844225995092093126389926459398739245741733599071246590089721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (958257861691844225995092093126389926459398739245741733599071246590089721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (958257861691844225995092093126389926459398739245741733599071246590089721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1466790230849241380529300553055818755016281863302373767578973313529 : Int) * 958257861691844225995092093126389926459398739245741733599071246590089721 = (1466790230849241380529300553055818755016281863302373767578973313529 : Int) * 958257861691844225995092093126389926459398739245741733599071246590089721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP2 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 2 q11EdgeS005G013082F01LogP2 q11EdgeS005G013082F01LogP3 q11EdgeS005G013082F01LogP2_exact hBridge19
theorem q11EdgeS005G013082F01LogP4_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F01LogP4 := by
  have hBridge1 : q11EdgeS005G013082F01LogP4 = N3.frac (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161) (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161) := by simp only [q11EdgeS005G013082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP3 = N3.frac (1466790230849241380529300553055818755016281863302373767578973313529) (958257861691844225995092093126389926459398739245741733599071246590089721) := by simp only [q11EdgeS005G013082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (958257861691844225995092093126389926459398739245741733599071246590089721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1466790230849241380529300553055818755016281863302373767578973313529 : Int) * (11362031865118516629609 : Int) * (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 : Int) = (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161 : Int) * 958257861691844225995092093126389926459398739245741733599071246590089721 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP3 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161) (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161 : Int) * 944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 = (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161 : Int) * 944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP3 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 3 q11EdgeS005G013082F01LogP3 q11EdgeS005G013082F01LogP4 q11EdgeS005G013082F01LogP3_exact hBridge19
theorem q11EdgeS005G013082F01LogP5_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F01LogP5 := by
  have hBridge1 : q11EdgeS005G013082F01LogP5 = N3.frac (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049) (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201) := by simp only [q11EdgeS005G013082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP4 = N3.frac (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161) (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161) := by simp only [q11EdgeS005G013082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16665717342353625611154162596197162756177978449153645065729750493683768634441011921680161 : Int) * (11362031865118516629609 : Int) * (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 : Int) = (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049 : Int) * 944734672534625081290746748174068715195954923241135083759356403736543655661377856832330105616161 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP4 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049) (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049 : Int) * 931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 = (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049 : Int) * 931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP4 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 4 q11EdgeS005G013082F01LogP4 q11EdgeS005G013082F01LogP5 q11EdgeS005G013082F01LogP4_exact hBridge19
theorem q11EdgeS005G013082F01LogP6_exact : (q11EdgeS005G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F01LogP6 := by
  have hBridge1 : q11EdgeS005G013082F01LogP6 = N3.frac (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841) (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841) := by simp only [q11EdgeS005G013082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F01LogP5 = N3.frac (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049) (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201) := by simp only [q11EdgeS005G013082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge10 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge9.trans hBridge8
  have hInt11 : (931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (189356411498880172941645707340238705205697477720877632566062171379521803756358218018198170751011185958200487049 : Int) * (11362031865118516629609 : Int) * (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 : Int) = (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841 : Int) * 931402326210314244895294183232662403155424704503572460630239250121319304550588925948843050621874844801141143600770264201 * 985887734713343869505641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F01LogP5 * (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841) (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841 : Int) * 918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 = (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841 : Int) * 918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F01LogP5 * (q11EdgeS005G013082F01LogY ^ 2)) = q11EdgeS005G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01LogY ^ 2) 5 q11EdgeS005G013082F01LogP5 q11EdgeS005G013082F01LogP6 q11EdgeS005G013082F01LogP5_exact hBridge19
def q11EdgeS005G013082F01LogPositive : QI := ⟨((2049385158755 : Rat) / 1099511627776), ((1024692579379 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082F01LogPositive_exact : logPos q11EdgeS005G013082F01LogArgument q11EdgeS005G013082F01LogK = q11EdgeS005G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082F01LogArgument q11EdgeS005G013082F01LogK q11EdgeS005G013082F01LogDown q11EdgeS005G013082F01LogUp q11EdgeS005G013082F01LogY q11EdgeS005G013082F01LogH0 q11EdgeS005G013082F01LogP6 q11EdgeS005G013082F01LogPositive
    q11EdgeS005G013082F01LogDown_exact q11EdgeS005G013082F01LogUp_exact q11EdgeS005G013082F01LogY_exact q11EdgeS005G013082F01LogH0_exact q11EdgeS005G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01LogDown = N3.frac (443162981741) (549755813888) := by simp only [q11EdgeS005G013082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F01LogUp = N3.frac (886325963483) (1099511627776) := by simp only [q11EdgeS005G013082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F01LogY = N3.frac (-106592832147) (992918795629) := by simp only [q11EdgeS005G013082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082F01LogH0 = N3.frac (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492) (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385) := by simp only [q11EdgeS005G013082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F01LogP6 = N3.frac (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841) (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841) := by simp only [q11EdgeS005G013082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (443162981741 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (992918795629 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-106592832147 : Int) * 1 < (0 : Int) * 992918795629 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082F01LogY) = N3.frac (106592832147) (992918795629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106592832147) (992918795629))
  have hInt18 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-106592832147 : Int) * (359977043687879195072093600510664581264578384005922364190550911384153506478206833712924758215507682327423024922679233392492 : Int) * (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) = (-38370972594595392898733142723106143194153244683067792020076796820628946151712978139510129536906169634716000790646145178528537126040324 : Int) * 992918795629 * 358589895590970984284688260544575025214838511233875397342642111296707932251976736490304574489421815248439340286296551717385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0) = N3.frac (-38370972594595392898733142723106143194153244683067792020076796820628946151712978139510129536906169634716000790646145178528537126040324) (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38370972594595392898733142723106143194153244683067792020076796820628946151712978139510129536906169634716000790646145178528537126040324 : Int) * (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) = (-76741945189190785797466285446212286388306489366135584040153593641257892303425956279020259073812339269432001581292290357057074252080648 : Int) * 1 * 356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) = N3.frac (-76741945189190785797466285446212286388306489366135584040153593641257892303425956279020259073812339269432001581292290357057074252080648) (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (911755756013944863026079848682185368873552077395413848941649907541848855015722611912023053784340552429948398351633470746489470675257975141185951719002176989 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (106592832147 : Int) * (2151473581314770820465391482315055453521224004581248625104910892650462529331071835660716657761286138452973421997681685264749734433841 : Int) * (911755756013944863026079848682185368873552077395413848941649907541848855015722611912023053784340552429948398351633470746489470675257975141185951719002176989 : Int) = (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 992918795629 * 918258129494225657773163524357362489097379883672321765358222992577682641896571441332299100236414014482668729462447973819057071170730610829857841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) = N3.frac (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627) (911755756013944863026079848682185368873552077395413848941649907541848855015722611912023053784340552429948398351633470746489470675257975141185951719002176989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (992918795629 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-106592832147 : Int) * (-106592832147 : Int) * (985887734713343869505641 : Int) = (11362031865118516629609 : Int) * 992918795629 * 992918795629 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) = N3.frac (11362031865118516629609) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082F01LogY ^ 2) = (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogY) := pow_two q11EdgeS005G013082F01LogY
  have hBridge39 : (q11EdgeS005G013082F01LogY ^ 2) = N3.frac (11362031865118516629609) (985887734713343869505641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 985887734713343869505641 - (11362031865118516629609 : Int) * 1) * (985887734713343869505641 : Int) = (974525702848225352876032 : Int) * 1 * 985887734713343869505641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2)) = N3.frac (974525702848225352876032) (985887734713343869505641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (911755756013944863026079848682185368873552077395413848941649907541848855015722611912023053784340552429948398351633470746489470675257975141185951719002176989 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (985887734713343869505641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (901248070819902199014784591104463813461510816204468758311318672004752419013756985634136566556947750417568620433648408231297827599323032972117378401963081728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (974525702848225352876032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 985887734713343869505641 * (901248070819902199014784591104463813461510816204468758311318672004752419013756985634136566556947750417568620433648408231297827599323032972117378401963081728 : Int) = (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 911755756013944863026079848682185368873552077395413848941649907541848855015722611912023053784340552429948398351633470746489470675257975141185951719002176989 * (974525702848225352876032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))) = N3.frac (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627) (901248070819902199014784591104463813461510816204468758311318672004752419013756985634136566556947750417568620433648408231297827599323032972117378401963081728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (901248070819902199014784591104463813461510816204468758311318672004752419013756985634136566556947750417568620433648408231297827599323032972117378401963081728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * (450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 : Int) = (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 1 * 901248070819902199014784591104463813461510816204468758311318672004752419013756985634136566556947750417568620433648408231297827599323032972117378401963081728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2)))) = N3.frac (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627) (450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G013082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G013082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((886325963483 : Int) * 549755813888 - (443162981741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (886325963482 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (443162981741 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (886325963482 : Int) = (1 : Int) * 1099511627776 * (443162981741 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) / q11EdgeS005G013082F01LogDown) = N3.frac (1) (886325963482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76741945189190785797466285446212286388306489366135584040153593641257892303425956279020259073812339269432001581292290357057074252080648 : Int) * 450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 - (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165) * (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) = (-37393499036806361129844850399826509153509017507172919824165691822406468543523261542219162665278648317645717881978784357133330042220020522628692284012357465763 : Int) * 356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 * 450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) = N3.frac (-37393499036806361129844850399826509153509017507172919824165691822406468543523261542219162665278648317645717881978784357133330042220020522628692284012357465763) (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-37393499036806361129844850399826509153509017507172919824165691822406468543523261542219162665278648317645717881978784357133330042220020522628692284012357465763 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) * (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Int) = (30838903564822564097636831567700038876086341307036789596628952342326889301143842444877433035192701910645450196310933104089374917999690144338363347280849474097788553397520589 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogK : Rat) * L2.lo)) = N3.frac (30838903564822564097636831567700038876086341307036789596628952342326889301143842444877433035192701910645450196310933104089374917999690144338363347280849474097788553397520589) (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76741945189190785797466285446212286388306489366135584040153593641257892303425956279020259073812339269432001581292290357057074252080648 : Int) * 450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 + (229331662321790321637640946697052224928184790422316193719482297045682688330900004370181939542475618150955598224051081300561551698469239789486627 : Int) * 356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165) * (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) = (-37393499036629775749857071852165525624552287293978217535540508353242467174798085872204369661913608224198011656002548546500810709618588127820870969374452762973 : Int) * 356050647254915766922637353725634393705949761554066946275710032193505015564203666950479114537426026397039337178932872183961625781310165 * 450624035409951099507392295552231906730755408102234379155659336002376209506878492817068283278473875208784310216824204115648913799661516486058689200981540864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) = N3.frac (-37393499036629775749857071852165525624552287293978217535540508353242467174798085872204369661913608224198011656002548546500810709618588127820870969374452762973) (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (886325963482 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-37393499036629775749857071852165525624552287293978217535540508353242467174798085872204369661913608224198011656002548546500810709618588127820870969374452762973 : Int) * 886325963482 + (1 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) * (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) = (-37393499036434034836490096441712087417023380608817277699829312747476225435604458840465460767470653491593943438224050413456454410583776828179307115715910191453 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 * 886325963482 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) / q11EdgeS005G013082F01LogDown)) = N3.frac (-37393499036434034836490096441712087417023380608817277699829312747476225435604458840465460767470653491593943438224050413456454410583776828179307115715910191453) (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-37393499036434034836490096441712087417023380608817277699829312747476225435604458840465460767470653491593943438224050413456454410583776828179307115715910191453 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640) * (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Int) = (30838903564858071900015984315713813295529154703463798223243561256825058610363545092547839988984171435530197540417738072879717392931090028581657077419156695114805706758567731 : Int) * 173490253632831173310346033787609284091340832119360235974928844360914840660148219734571289062212441955381959433477318584524831812869683847132595342377893232640 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) / q11EdgeS005G013082F01LogDown)) + ((q11EdgeS005G013082F01LogK : Rat) * L2.hi)) = N3.frac (30838903564858071900015984315713813295529154703463798223243561256825058610363545092547839988984171435530197540417738072879717392931090028581657077419156695114805706758567731) (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2049385158755 : Int) * 16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 ≤ (30838903564822564097636831567700038876086341307036789596628952342326889301143842444877433035192701910645450196310933104089374917999690144338363347280849474097788553397520589 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (30838903564822564097636831567700038876086341307036789596628952342326889301143842444877433035192701910645450196310933104089374917999690144338363347280849474097788553397520589 : Int) * 1099511627776 < ((2049385158755 : Int)+1) * 16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogK : Rat) * L2.lo))) = N3.frac (2049385158755) 1099511627776 := root129_rdn_cert (2049385158755 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2049385158758 : Int)-1) * 16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 < (30838903564858071900015984315713813295529154703463798223243561256825058610363545092547839988984171435530197540417738072879717392931090028581657077419156695114805706758567731 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (30838903564858071900015984315713813295529154703463798223243561256825058610363545092547839988984171435530197540417738072879717392931090028581657077419156695114805706758567731 : Int) * 1099511627776 ≤ (2049385158758 : Int) * 16545319903643719988855937365303924950727542125640891644947895465938076082243749593217018991681331821001239722583515032246096783911674866402873548734464000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) / q11EdgeS005G013082F01LogDown)) + ((q11EdgeS005G013082F01LogK : Rat) * L2.hi))) = N3.frac (2049385158758) 1099511627776 := root129_rup_cert (2049385158758 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082F01LogPositive.lo = N3.frac (2049385158755) (1099511627776) := by simp only [q11EdgeS005G013082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082F01LogPositive.hi = N3.frac (1024692579379) (549755813888) := by simp only [q11EdgeS005G013082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2049385158755 : Int) * 1099511627776 = (2049385158755 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogK : Rat) * L2.lo))) = q11EdgeS005G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2049385158758 : Int) * 549755813888 = (1024692579379 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082F01LogY * q11EdgeS005G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F01LogY) * q11EdgeS005G013082F01LogP6) / ((1 : Rat) - (q11EdgeS005G013082F01LogY ^ 2))))) + ((q11EdgeS005G013082F01LogUp - q11EdgeS005G013082F01LogDown) / q11EdgeS005G013082F01LogDown)) + ((q11EdgeS005G013082F01LogK : Rat) * L2.hi))) = q11EdgeS005G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082F01LogValue : QI := ⟨((2049385158755 : Rat) / 1099511627776), ((1024692579379 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082F01LogValue_exact : logI q11EdgeS005G013082F01LogArgument = q11EdgeS005G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082F01LogArgument q11EdgeS005G013082F01LogK q11EdgeS005G013082F01LogPositive q11EdgeS005G013082F01LogValue q11EdgeS005G013082F01LogK_exact q11EdgeS005G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01LogArgument = N3.frac (292802934465279066834768917676841275186761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (292802934465279066834768917676841275186761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F01LogPositive.lo = N3.frac (2049385158755) (1099511627776) := by simp only [q11EdgeS005G013082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082F01LogPositive.hi = N3.frac (1024692579379) (549755813888) := by simp only [q11EdgeS005G013082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082F01LogValue.lo = N3.frac (2049385158755) (1099511627776) := by simp only [q11EdgeS005G013082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082F01LogValue.hi = N3.frac (1024692579379) (549755813888) := by simp only [q11EdgeS005G013082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2049385158755 : Int) * 1099511627776 = (2049385158755 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F01LogPositive.lo = q11EdgeS005G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1024692579379 : Int) * 549755813888 = (1024692579379 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082F01LogPositive.hi = q11EdgeS005G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082F01AtanMagnitude : Rat := ((487351883798290017181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082F01AtanReduced : Rat := ((235140544831250000000 : Rat) / 487351883798290017181)
def q11EdgeS005G013082F01AtanRatio : Rat := ((-17070794135790017181 : Rat) / 1209844312427830034362)
def q11EdgeS005G013082F01AtanDown : Rat := ((-7757004953 : Rat) / 549755813888)
def q11EdgeS005G013082F01AtanUp : Rat := ((-15514009905 : Rat) / 1099511627776)
def q11EdgeS005G013082F01AtanIndex : Nat := 2
theorem q11EdgeS005G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082F01AtanArgument = q11EdgeS005G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082F01AtanArgument = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (487351883798290017181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082F01AtanMagnitude = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (487351883798290017181 : Int) * 235140544831250000000 = (487351883798290017181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F01AtanArgument = q11EdgeS005G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082F01AtanMagnitude = q11EdgeS005G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G013082F01AtanMagnitude = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (487351883798290017181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (487351883798290017181 : Int) = (235140544831250000000 : Int) * 1 * (487351883798290017181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082F01AtanMagnitude) = N3.frac (235140544831250000000) (487351883798290017181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082F01AtanReduced = N3.frac (235140544831250000000) (487351883798290017181) := by simp only [q11EdgeS005G013082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 487351883798290017181 = (235140544831250000000 : Int) * 487351883798290017181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082F01AtanMagnitude) = q11EdgeS005G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082F01AtanIndex_exact : atIdx q11EdgeS005G013082F01AtanReduced = q11EdgeS005G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G013082F01AtanReduced = N3.frac (235140544831250000000) (487351883798290017181) := by simp only [q11EdgeS005G013082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (487351883798290017181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 487351883798290017181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (487351883798290017181 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 487351883798290017181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (487351883798290017181 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (235140544831250000000 : Int) * 8 < (5 : Int) * 487351883798290017181 := by decide +kernel
  have hBridge37 : q11EdgeS005G013082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G013082F01AtanIndex]
theorem q11EdgeS005G013082F01AtanRatio_exact : (q11EdgeS005G013082F01AtanReduced - (q11EdgeS005G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082F01AtanReduced * ((q11EdgeS005G013082F01AtanIndex : Rat) / 4)) = q11EdgeS005G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G013082F01AtanReduced = N3.frac (235140544831250000000) (487351883798290017181) := by simp only [q11EdgeS005G013082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G013082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G013082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (974703767596580034362 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 2 - (1 : Int) * 487351883798290017181) * (974703767596580034362 : Int) = (-17070794135790017181 : Int) * 487351883798290017181 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082F01AtanReduced - ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17070794135790017181) (974703767596580034362) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (1 : Int) * (487351883798290017181 : Int) = (117570272415625000000 : Int) * 487351883798290017181 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F01AtanReduced * ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (117570272415625000000) (487351883798290017181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 487351883798290017181 + (117570272415625000000 : Int) * 1) * (487351883798290017181 : Int) = (604922156213915017181 : Int) * 1 * 487351883798290017181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082F01AtanReduced * ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (604922156213915017181) (487351883798290017181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (974703767596580034362 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (487351883798290017181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1209844312427830034362 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (604922156213915017181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-17070794135790017181 : Int) * 487351883798290017181 * (1209844312427830034362 : Int) = (-17070794135790017181 : Int) * 974703767596580034362 * (604922156213915017181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082F01AtanReduced - ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F01AtanReduced * ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17070794135790017181) (1209844312427830034362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082F01AtanRatio = N3.frac (-17070794135790017181) (1209844312427830034362) := by simp only [q11EdgeS005G013082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1209844312427830034362 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1209844312427830034362 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-17070794135790017181 : Int) * 1209844312427830034362 = (-17070794135790017181 : Int) * 1209844312427830034362 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082F01AtanReduced - ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F01AtanReduced * ((q11EdgeS005G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082F01AtanDown_exact : rdn q11EdgeS005G013082F01AtanRatio = q11EdgeS005G013082F01AtanDown := by
  have hBridge1 : q11EdgeS005G013082F01AtanRatio = N3.frac (-17070794135790017181) (1209844312427830034362) := by simp only [q11EdgeS005G013082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1209844312427830034362 : Nat) := by decide +kernel
  have hInt3 : (-15514009906 : Int) * 1209844312427830034362 ≤ (-17070794135790017181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17070794135790017181 : Int) * 1099511627776 < ((-15514009906 : Int)+1) * 1209844312427830034362 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082F01AtanRatio) = N3.frac (-15514009906) 1099511627776 := root129_rdn_cert (-15514009906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-15514009906 : Int) * 549755813888 = (-7757004953 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082F01AtanRatio) = q11EdgeS005G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082F01AtanUp_exact : rup q11EdgeS005G013082F01AtanRatio = q11EdgeS005G013082F01AtanUp := by
  have hBridge1 : q11EdgeS005G013082F01AtanRatio = N3.frac (-17070794135790017181) (1209844312427830034362) := by simp only [q11EdgeS005G013082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1209844312427830034362 : Nat) := by decide +kernel
  have hInt3 : ((-15514009905 : Int)-1) * 1209844312427830034362 < (-17070794135790017181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17070794135790017181 : Int) * 1099511627776 ≤ (-15514009905 : Int) * 1209844312427830034362 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082F01AtanRatio) = N3.frac (-15514009905) 1099511627776 := root129_rup_cert (-15514009905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F01AtanUp = N3.frac (-15514009905) (1099511627776) := by simp only [q11EdgeS005G013082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-15514009905 : Int) * 1099511627776 = (-15514009905 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082F01AtanRatio) = q11EdgeS005G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082F01AtanH0 : Rat := ((8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G013082F01AtanH1 : Rat := ((9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G013082F01AtanH2 : Rat := ((19128920644615871969286029266151394007524612472916494922938423535306679637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G013082F01AtanH3 : Rat := ((9041641317348750195814666405011059512822758010975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G013082F01AtanH4 : Rat := ((3324004463807662431652103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F01AtanP1 : Rat := ((60171125840866532209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G013082F01AtanP2 : Rat := ((3620564384957396142785055239189234419681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G013082F01AtanP3 : Rat := ((217853435222231022000574025719102337168486494327745010005329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G013082F01AtanP4 : Rat := ((13108486465621928208809706507181988231377506694258862607579197183110004840141761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G013082F01AtanP5 : Rat := ((788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G013082F01AtanP6 : Rat := ((47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G013082F01AtanH6_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 6 0 = q11EdgeS005G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082F01AtanH5_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 5 1 = q11EdgeS005G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-60171125840866532209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH6)) = q11EdgeS005G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 5 0 q11EdgeS005G013082F01AtanH6 q11EdgeS005G013082F01AtanH5 q11EdgeS005G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3612306fc27758bb : q11EdgeS005G013082F01AtanH4 = N3.frac (3324004463807662431652103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanH4_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 4 2 = q11EdgeS005G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH4 = N3.frac (3324004463807662431652103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3612306fc27758bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60171125840866532209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-60171125840866532209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH5) = N3.frac (-60171125840866532209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-60171125840866532209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324004463807662431652103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH5)) = N3.frac (3324004463807662431652103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324004463807662431652103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324004463807662431652103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH5)) = q11EdgeS005G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 4 1 q11EdgeS005G013082F01AtanH5 q11EdgeS005G013082F01AtanH4 q11EdgeS005G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec0fc34ceb7a5f83 : q11EdgeS005G013082F01AtanH3 = N3.frac (9041641317348750195814666405011059512822758010975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanH3_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 3 3 = q11EdgeS005G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH3 = N3.frac (9041641317348750195814666405011059512822758010975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec0fc34ceb7a5f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH4 = N3.frac (3324004463807662431652103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3612306fc27758bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60171125840866532209 : Int) * (3324004463807662431652103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-200009090887372938661928202991667328332085527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH4) = N3.frac (-200009090887372938661928202991667328332085527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-200009090887372938661928202991667328332085527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041641317348750195814666405011059512822758010975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH4)) = N3.frac (9041641317348750195814666405011059512822758010975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041641317348750195814666405011059512822758010975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041641317348750195814666405011059512822758010975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH4)) = q11EdgeS005G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 3 2 q11EdgeS005G013082F01AtanH4 q11EdgeS005G013082F01AtanH3 q11EdgeS005G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_932346589bcee202 : q11EdgeS005G013082F01AtanH2 = N3.frac (19128920644615871969286029266151394007524612472916494922938423535306679637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanH2_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 2 4 = q11EdgeS005G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH2 = N3.frac (19128920644615871969286029266151394007524612472916494922938423535306679637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_932346589bcee202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH3 = N3.frac (9041641317348750195814666405011059512822758010975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec0fc34ceb7a5f83
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-60171125840866532209 : Int) * (9041641317348750195814666405011059512822758010975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-544045737514169896622796816104109333972319587963321594418722612993775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH3) = N3.frac (-544045737514169896622796816104109333972319587963321594418722612993775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-544045737514169896622796816104109333972319587963321594418722612993775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128920644615871969286029266151394007524612472916494922938423535306679637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH3)) = N3.frac (19128920644615871969286029266151394007524612472916494922938423535306679637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128920644615871969286029266151394007524612472916494922938423535306679637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128920644615871969286029266151394007524612472916494922938423535306679637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH3)) = q11EdgeS005G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 2 3 q11EdgeS005G013082F01AtanH3 q11EdgeS005G013082F01AtanH2 q11EdgeS005G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ce23b86d1e5f15b : q11EdgeS005G013082F01AtanH1 = N3.frac (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanH1_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 1 5 = q11EdgeS005G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH1 = N3.frac (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ce23b86d1e5f15b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH2 = N3.frac (19128920644615871969286029266151394007524612472916494922938423535306679637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_932346589bcee202
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-60171125840866532209 : Int) * (19128920644615871969286029266151394007524612472916494922938423535306679637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1151008691307131376587202977421524984411022180382861672887874268132267020347519406678304928133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH2) = N3.frac (-1151008691307131376587202977421524984411022180382861672887874268132267020347519406678304928133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1151008691307131376587202977421524984411022180382861672887874268132267020347519406678304928133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH2)) = N3.frac (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH2)) = q11EdgeS005G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 1 4 q11EdgeS005G013082F01AtanH2 q11EdgeS005G013082F01AtanH1 q11EdgeS005G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_395cdf402a73e146 : q11EdgeS005G013082F01AtanH0 = N3.frac (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanH0_exact : hsum (-q11EdgeS005G013082F01AtanDown ^ 2) 0 6 = q11EdgeS005G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge8 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (-60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F01AtanH0 = N3.frac (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_395cdf402a73e146
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F01AtanH1 = N3.frac (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ce23b86d1e5f15b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-60171125840866532209 : Int) * (9635821751029986404429077135404737429570759772045921627736616254773523136404026837142232673242747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-579798243161384211461841395813775070800833982662095796908396859959290647094152391698523257851933072729819492751138123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH1) = N3.frac (-579798243161384211461841395813775070800833982662095796908396859959290647094152391698523257851933072729819492751138123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-579798243161384211461841395813775070800833982662095796908396859959290647094152391698523257851933072729819492751138123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH1)) = N3.frac (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F01AtanDown ^ 2)) * q11EdgeS005G013082F01AtanH1)) = q11EdgeS005G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F01AtanDown ^ 2) 0 5 q11EdgeS005G013082F01AtanH1 q11EdgeS005G013082F01AtanH0 q11EdgeS005G013082F01AtanH1_exact hBridge33
theorem q11EdgeS005G013082F01AtanP0_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_66f50baf4970dff3 : q11EdgeS005G013082F01AtanP1 = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP1_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP1 = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66f50baf4970dff3
  have hBridge2 : q11EdgeS005G013082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP0 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60171125840866532209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (60171125840866532209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP0 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 0 q11EdgeS005G013082F01AtanP0 q11EdgeS005G013082F01AtanP1 q11EdgeS005G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_251cfb4b5de90c54 : q11EdgeS005G013082F01AtanP2 = N3.frac (3620564384957396142785055239189234419681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP2_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP2 = N3.frac (3620564384957396142785055239189234419681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_251cfb4b5de90c54
  have hBridge2 : q11EdgeS005G013082F01AtanP1 = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66f50baf4970dff3
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60171125840866532209 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3620564384957396142785055239189234419681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP1 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (3620564384957396142785055239189234419681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3620564384957396142785055239189234419681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3620564384957396142785055239189234419681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP1 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 1 q11EdgeS005G013082F01AtanP1 q11EdgeS005G013082F01AtanP2 q11EdgeS005G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84e3397ca44a84e0 : q11EdgeS005G013082F01AtanP3 = N3.frac (217853435222231022000574025719102337168486494327745010005329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP3_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP3 = N3.frac (217853435222231022000574025719102337168486494327745010005329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84e3397ca44a84e0
  have hBridge2 : q11EdgeS005G013082F01AtanP2 = N3.frac (3620564384957396142785055239189234419681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_251cfb4b5de90c54
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3620564384957396142785055239189234419681 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (217853435222231022000574025719102337168486494327745010005329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP2 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (217853435222231022000574025719102337168486494327745010005329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217853435222231022000574025719102337168486494327745010005329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (217853435222231022000574025719102337168486494327745010005329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP2 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 2 q11EdgeS005G013082F01AtanP2 q11EdgeS005G013082F01AtanP3 q11EdgeS005G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e60d1c3a9840576 : q11EdgeS005G013082F01AtanP4 = N3.frac (13108486465621928208809706507181988231377506694258862607579197183110004840141761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP4_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP4 = N3.frac (13108486465621928208809706507181988231377506694258862607579197183110004840141761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e60d1c3a9840576
  have hBridge2 : q11EdgeS005G013082F01AtanP3 = N3.frac (217853435222231022000574025719102337168486494327745010005329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84e3397ca44a84e0
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217853435222231022000574025719102337168486494327745010005329 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13108486465621928208809706507181988231377506694258862607579197183110004840141761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP3 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (13108486465621928208809706507181988231377506694258862607579197183110004840141761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13108486465621928208809706507181988231377506694258862607579197183110004840141761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13108486465621928208809706507181988231377506694258862607579197183110004840141761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP3 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 3 q11EdgeS005G013082F01AtanP3 q11EdgeS005G013082F01AtanP4 q11EdgeS005G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48d7bf95436fca3e : q11EdgeS005G013082F01AtanP5 = N3.frac (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP5_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP5 = N3.frac (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48d7bf95436fca3e
  have hBridge2 : q11EdgeS005G013082F01AtanP4 = N3.frac (13108486465621928208809706507181988231377506694258862607579197183110004840141761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e60d1c3a9840576
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13108486465621928208809706507181988231377506694258862607579197183110004840141761 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP4 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP4 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 4 q11EdgeS005G013082F01AtanP4 q11EdgeS005G013082F01AtanP5 q11EdgeS005G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66736d4cdf3783a6 : q11EdgeS005G013082F01AtanP6 = N3.frac (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanP6_exact : (q11EdgeS005G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G013082F01AtanP6 = N3.frac (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66736d4cdf3783a6
  have hBridge2 : q11EdgeS005G013082F01AtanP5 = N3.frac (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48d7bf95436fca3e
  have hBridge3 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7757004953 : Int) * (-7757004953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60171125840866532209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F01AtanDown ^ 2) = (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanDown) := pow_two q11EdgeS005G013082F01AtanDown
  have hBridge10 : (q11EdgeS005G013082F01AtanDown ^ 2) = N3.frac (60171125840866532209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788752388706232801849436618866733565891925074472839981484606831304258725676705874554332972032480049 : Int) * (60171125840866532209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F01AtanP5 * (q11EdgeS005G013082F01AtanDown ^ 2)) = N3.frac (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F01AtanP5 * (q11EdgeS005G013082F01AtanDown ^ 2)) = q11EdgeS005G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F01AtanDown ^ 2) 5 q11EdgeS005G013082F01AtanP5 q11EdgeS005G013082F01AtanP6 q11EdgeS005G013082F01AtanP5_exact hBridge19
def q11EdgeS005G013082F01AtanSeries : QI := ⟨((-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737 : Rat) / (45045 * 2 ^ 507)), ((-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082F01AtanShifted : QI := ⟨((809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G013082F01AtanPositive : QI := ⟨((403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Rat) / (859165191650390625 * 2 ^ 507)), ((2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G013082F01AtanValue : QI := ⟨((77052241835 : Rat) / 68719476736), ((616417934681 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5815534d34b1cffb : q11EdgeS005G013082F01AtanSeries.lo = N3.frac (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34c3d97ccbd9a0b4 : q11EdgeS005G013082F01AtanSeries.hi = N3.frac (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanSeries_exact : atser q11EdgeS005G013082F01AtanRatio = q11EdgeS005G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082F01AtanRatio q11EdgeS005G013082F01AtanDown q11EdgeS005G013082F01AtanUp q11EdgeS005G013082F01AtanH0 q11EdgeS005G013082F01AtanP6 q11EdgeS005G013082F01AtanSeries
    q11EdgeS005G013082F01AtanDown_exact q11EdgeS005G013082F01AtanUp_exact q11EdgeS005G013082F01AtanH0_exact q11EdgeS005G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01AtanDown = N3.frac (-7757004953) (549755813888) := by simp only [q11EdgeS005G013082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F01AtanUp = N3.frac (-15514009905) (1099511627776) := by simp only [q11EdgeS005G013082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F01AtanH0 = N3.frac (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_395cdf402a73e146
  have hBridge7 : q11EdgeS005G013082F01AtanP6 = N3.frac (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66736d4cdf3783a6
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7757004953 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7757004953 : Int) * (8737209095869278325903538091212034022343682146635755357287305148465571969400127272795529161425426959432548003637688378037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-67774574232054643814569293173755913684524455079711226593373910680669842116614751693905301861432973464458004933627810765903545417261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) = N3.frac (-67774574232054643814569293173755913684524455079711226593373910680669842116614751693905301861432973464458004933627810765903545417261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082F01AtanDown) = N3.frac (7757004953) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7757004953) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7757004953 : Int) * (47460119238126808062157874088789195181787037209423403078138987208991578567637677999144184138748400636445206316608398241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) = N3.frac (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat)) = N3.frac (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-67774574232054643814569293173755913684524455079711226593373910680669842116614751693905301861432973464458004933627810765903545417261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) - (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat))) = N3.frac (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-67774574232054643814569293173755913684524455079711226593373910680669842116614751693905301861432973464458004933627810765903545417261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (368148380000120236580238961174688148798005783024692635951239569802551321084454113748780566125415382957733817711038231316833487673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-266286906283187357595921667029850876102667454406863155766662813561704923748901238222711612877060088814555198241587369740237891738737730759687513720194750847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) + (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat))) = N3.frac (-266286906283187357595921667029850876102667454406863155766662813561704923748901238222711612877060088814555198241587369740237891738737730759687513720194750847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-15514009905 : Int) * 549755813888 - (-7757004953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082F01AtanUp - q11EdgeS005G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-266286906283187357595921667029850876102667454406863155766662813561704923748901238222711612877060088814555198241587369740237891738737730759687513720194750847 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) + (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F01AtanUp - q11EdgeS005G013082F01AtanDown)) = N3.frac (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082F01AtanSeries.lo = N3.frac (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5815534d34b1cffb
  have hBridge53 : q11EdgeS005G013082F01AtanSeries.hi = N3.frac (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c3d97ccbd9a0b4
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) - (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat))) = q11EdgeS005G013082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082F01AtanDown * q11EdgeS005G013082F01AtanH0) + (((-q11EdgeS005G013082F01AtanDown) * q11EdgeS005G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F01AtanUp - q11EdgeS005G013082F01AtanDown)) = q11EdgeS005G013082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b79a49bd7b3fa810 : q11EdgeS005G013082F01AtanShifted.lo = N3.frac (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_506eb4a082491481 : q11EdgeS005G013082F01AtanShifted.hi = N3.frac (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanShifted_exact : atanS q11EdgeS005G013082F01AtanReduced = q11EdgeS005G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082F01AtanReduced q11EdgeS005G013082F01AtanRatio q11EdgeS005G013082F01AtanIndex q11EdgeS005G013082F01AtanSeries q11EdgeS005G013082F01AtanShifted
    q11EdgeS005G013082F01AtanIndex_exact q11EdgeS005G013082F01AtanRatio_exact q11EdgeS005G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F01AtanSeries.lo = N3.frac (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5815534d34b1cffb
  have hBridge9 : q11EdgeS005G013082F01AtanSeries.hi = N3.frac (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c3d97ccbd9a0b4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-266286906283187357595924218298124276935906955462864096355533983741781284868868380312930344557715204081563477290910618868841788834094468254630539376264324737 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G013082F01AtanSeries.lo) = N3.frac (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-266286906266021932370215628203851846901491529572580245203144304590702637952230721868324852335273078510295555194603189550740362279713627480332833445338569087 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G013082F01AtanSeries.hi) = N3.frac (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082F01AtanShifted.lo = N3.frac (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b79a49bd7b3fa810
  have hBridge21 : q11EdgeS005G013082F01AtanShifted.hi = N3.frac (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_506eb4a082491481
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G013082F01AtanSeries.lo) = q11EdgeS005G013082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G013082F01AtanSeries.hi) = q11EdgeS005G013082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d83a9b3df18ed406 : q11EdgeS005G013082F01AtanPositive.lo = N3.frac (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_396ae5d2ebd3c0e0 : q11EdgeS005G013082F01AtanPositive.hi = N3.frac (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F01AtanPositive_exact : atanP q11EdgeS005G013082F01AtanMagnitude = q11EdgeS005G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082F01AtanMagnitude q11EdgeS005G013082F01AtanReduced q11EdgeS005G013082F01AtanShifted q11EdgeS005G013082F01AtanPositive
    q11EdgeS005G013082F01AtanReduced_exact q11EdgeS005G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01AtanMagnitude = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (487351883798290017181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082F01AtanShifted.lo = N3.frac (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b79a49bd7b3fa810
  have hBridge24 : q11EdgeS005G013082F01AtanShifted.hi = N3.frac (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_506eb4a082491481
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (161827191950782523046717420634536367826212866989088036877086535410648928806758568521128089240319695497438201251045954952818635482779436517894571550146300657542913824898493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F01AtanShifted.hi) = N3.frac (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (809135959752275592714992153953392470598610542896350318773376487974487175985959510497799006323096552788091304806423352104101367286423717477805242773845921335252262196693839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F01AtanShifted.lo) = N3.frac (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082F01AtanPositive.lo = N3.frac (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83a9b3df18ed406
  have hBridge46 : q11EdgeS005G013082F01AtanPositive.hi = N3.frac (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_396ae5d2ebd3c0e0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F01AtanShifted.hi) = q11EdgeS005G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F01AtanShifted.lo) = q11EdgeS005G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082F01AtanValue_exact : atanI q11EdgeS005G013082F01AtanArgument = q11EdgeS005G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082F01AtanArgument q11EdgeS005G013082F01AtanMagnitude q11EdgeS005G013082F01AtanPositive q11EdgeS005G013082F01AtanValue
    q11EdgeS005G013082F01AtanMagnitude_exact q11EdgeS005G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01AtanArgument = N3.frac (487351883798290017181) (235140544831250000000) := by simp only [q11EdgeS005G013082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (487351883798290017181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F01AtanPositive.lo = N3.frac (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83a9b3df18ed406
  have hBridge10 : q11EdgeS005G013082F01AtanPositive.hi = N3.frac (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_396ae5d2ebd3c0e0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1232835869360 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269918775829795542526477226633621442792492757069957215659348207696812616719779317379600988028791925041267225428017412912056670607897026825643873837510073553964986875772928 rfl
  have hInt13 : (403636015531163202782700758756708711688665863819796888852595650299131763434078874169511704404697085544716994696167255359931101222780429092630422882925353252210135973249603 : Int) * 1099511627776 < ((1232835869360 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90066282599603164833737934239423488388167987471082465596205648933779050416569719057696134307195264311422449099633816088456491797155237652108039065965126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS005G013082F01AtanPositive.lo) = N3.frac (1232835869360) 1099511627776 := root129_rdn_cert (1232835869360 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1232835869362 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1349593891023477959562890369455814825285648140162429475417395461438196172368307505507527562491657788570710119439351858736925392200057883220874191184250416577758799956279295 rfl
  have hInt17 : (2018180077657453036441098369463567894659788490169900433154550959187942277249616549371164753580396078333617102988042379193464558104566891299832558451638654825456784616633521 : Int) * 1099511627776 ≤ (1232835869362 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 450331401123515577238185434909409830617655582542768930860373821714762163313437676678958049188278158192738253198904286265640419825203439167885373333125583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS005G013082F01AtanPositive.hi) = N3.frac (1232835869362) 1099511627776 := root129_rup_cert (1232835869362 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082F01AtanValue.lo = N3.frac (77052241835) (68719476736) := by simp only [q11EdgeS005G013082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082F01AtanValue.hi = N3.frac (616417934681) (549755813888) := by simp only [q11EdgeS005G013082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1232835869360 : Int) * 68719476736 = (77052241835 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082F01AtanPositive.lo) = q11EdgeS005G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1232835869362 : Int) * 549755813888 = (616417934681 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082F01AtanPositive.hi) = q11EdgeS005G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082F01 : EV := ⟨⟨((1189340255389 : Rat) / 1099511627776), ((297335063849 : Rat) / 274877906944)⟩, ⟨((2049385158755 : Rat) / 2199023255552), ((1024692579379 : Rat) / 1099511627776)⟩, ⟨((77052241835 : Rat) / 68719476736), ((616417934681 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G013082F01AtU_exact : edge q11EdgeS005G013082F01U q11EdgeS005G013082Y = q11EdgeS005G013082F01 := by
  refine q11Edge082_exact q11EdgeS005G013082F01U q11EdgeS005G013082Y q11EdgeS005G013082F01LogArgument q11EdgeS005G013082F01AtanArgument q11EdgeS005G013082F01LogValue q11EdgeS005G013082F01AtanValue q11EdgeS005G013082F01
    q11EdgeS005G013082F01LogArgument_exact q11EdgeS005G013082F01AtanArgument_exact q11EdgeS005G013082F01LogValue_exact q11EdgeS005G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F01U = N3.frac (487351883798290017181) (213081574157867845000) := by simp only [q11EdgeS005G013082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (213081574157867845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (487351883798290017181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082F01LogValue.lo = N3.frac (2049385158755) (1099511627776) := by simp only [q11EdgeS005G013082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082F01LogValue.hi = N3.frac (1024692579379) (549755813888) := by simp only [q11EdgeS005G013082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2049385158755 : Int) * (2199023255552 : Int) = (2049385158755 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) = N3.frac (2049385158755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1024692579379 : Int) * (1099511627776 : Int) = (1024692579379 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) = N3.frac (1024692579379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082F01AtanValue.lo = N3.frac (77052241835) (68719476736) := by simp only [q11EdgeS005G013082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082F01AtanValue.hi = N3.frac (616417934681) (549755813888) := by simp only [q11EdgeS005G013082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2049385158755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-149638096797 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (-149638096797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (487351883798290017181 : Int) * (-149638096797 : Int) * (468571336902779461306878525440000 : Int) = (-72926408362008817614009271069257 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (-72926408362008817614009271069257) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (183035678477648227072999424 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (77052241835 : Int) * (183035678477648227072999424 : Int) = (226476326569389178316796875 : Int) * 42616314831573569 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.lo) = N3.frac (226476326569389178316796875) (183035678477648227072999424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (183035678477648227072999424 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-72926408362008817614009271069257 : Int) * 183035678477648227072999424 + (226476326569389178316796875 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (506852987655627478876990728930743 : Int) * 468571336902779461306878525440000 * 183035678477648227072999424 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.lo)) = N3.frac (506852987655627478876990728930743) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1024692579379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-74819048397 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (-74819048397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (487351883798290017181 : Int) * (-74819048397 : Int) * (234285668451389730653439262720000 : Int) = (-36463204180273380981307200508857 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (-36463204180273380981307200508857) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (616417934681 : Int) * (1464285427821185816583995392 : Int) = (1811810612558052683344765625 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.hi) = N3.frac (1811810612558052683344765625) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-36463204180273380981307200508857 : Int) * 1464285427821185816583995392 + (1811810612558052683344765625 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (253426493829015048353855299491143 : Int) * 234285668451389730653439262720000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.hi)) = N3.frac (253426493829015048353855299491143) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt79 : (1189340255389 : Int) * 468571336902779461306878525440000 ≤ (506852987655627478876990728930743 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (506852987655627478876990728930743 : Int) * 1099511627776 < ((1189340255389 : Int)+1) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.lo))) = N3.frac (1189340255389) 1099511627776 := root129_rdn_cert (1189340255389 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt83 : ((1189340255396 : Int)-1) * 234285668451389730653439262720000 < (253426493829015048353855299491143 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (253426493829015048353855299491143 : Int) * 1099511627776 ≤ (1189340255396 : Int) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.hi))) = N3.frac (1189340255396) 1099511627776 := root129_rup_cert (1189340255396 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082F01.g.lo = N3.frac (1189340255389) (1099511627776) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1189340255389 : Int) * 1099511627776 = (1189340255389 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.lo))) = q11EdgeS005G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082F01.g.hi = N3.frac (297335063849) (274877906944) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1189340255396 : Int) * 274877906944 = (297335063849 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F01AtanValue.hi))) = q11EdgeS005G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082F01.l.lo = N3.frac (2049385158755) (2199023255552) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2049385158755 : Int) * 2199023255552 = (2049385158755 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.lo) = q11EdgeS005G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082F01.l.hi = N3.frac (1024692579379) (1099511627776) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1024692579379 : Int) * 1099511627776 = (1024692579379 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F01LogValue.hi) = q11EdgeS005G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082F01.a.lo = N3.frac (77052241835) (68719476736) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (77052241835 : Int) * 68719476736 = (77052241835 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082F01AtanValue.lo = q11EdgeS005G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082F01.a.hi = N3.frac (616417934681) (549755813888) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (616417934681 : Int) * 549755813888 = (616417934681 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082F01AtanValue.hi = q11EdgeS005G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082F01_exact : edge (q11EdgeS005G013082X + frequencyEdge 1) q11EdgeS005G013082Y = q11EdgeS005G013082F01 := by
  rw [q11EdgeS005G013082F01U_exact]
  exact q11EdgeS005G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
