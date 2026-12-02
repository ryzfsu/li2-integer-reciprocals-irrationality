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

def q11EdgeS005G013082F03U : Rat := ((913515032114025707181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082F03LogArgument : Rat := ((889800789721826510192526113982127154966761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082F03AtanArgument : Rat := ((913515032114025707181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082F03U_exact : q11EdgeS005G013082X + frequencyEdge 3 = q11EdgeS005G013082F03U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 2 + (7 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (913515032114025707181 : Int) * 213081574157867845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X + frequencyEdge 3) = N3.frac (913515032114025707181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082F03U = N3.frac (913515032114025707181) (213081574157867845000) := by simp only [q11EdgeS005G013082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (913515032114025707181 : Int) * 213081574157867845000 = (913515032114025707181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X + frequencyEdge 3) = q11EdgeS005G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082F03LogArgument_exact : q11EdgeS005G013082F03U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082F03LogArgument := by
  have hBridge1 : q11EdgeS005G013082F03U = N3.frac (913515032114025707181) (213081574157867845000) := by simp only [q11EdgeS005G013082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (913515032114025707181 : Int) * (913515032114025707181 : Int) * (45403757245594933818098316484944025000000 : Int) = (834509713898289419101549551482127154966761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03U * q11EdgeS005G013082F03U) = N3.frac (834509713898289419101549551482127154966761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03U ^ 2) = (q11EdgeS005G013082F03U * q11EdgeS005G013082F03U) := pow_two q11EdgeS005G013082F03U
  have hBridge8 : (q11EdgeS005G013082F03U ^ 2) = N3.frac (834509713898289419101549551482127154966761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((834509713898289419101549551482127154966761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082F03U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082F03LogArgument = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 = (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082F03U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082F03AtanArgument_exact : q11EdgeS005G013082F03U / q11EdgeS005G013082Y = q11EdgeS005G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G013082F03U = N3.frac (913515032114025707181) (213081574157867845000) := by simp only [q11EdgeS005G013082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (913515032114025707181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (913515032114025707181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03U / q11EdgeS005G013082Y) = N3.frac (913515032114025707181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082F03AtanArgument = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (913515032114025707181 : Int) * 235140544831250000000 = (913515032114025707181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F03U / q11EdgeS005G013082Y) = q11EdgeS005G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082F03LogK : Int := 4
def q11EdgeS005G013082F03LogDown : Rat := ((1346730939869 : Rat) / 1099511627776)
def q11EdgeS005G013082F03LogUp : Rat := ((673365469935 : Rat) / 549755813888)
def q11EdgeS005G013082F03LogY : Rat := ((247219312093 : Rat) / 2446242567645)
theorem q11EdgeS005G013082F03LogK_exact : logRed q11EdgeS005G013082F03LogArgument = q11EdgeS005G013082F03LogK := by
  have hBridge1 : q11EdgeS005G013082F03LogArgument = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9876356202037191299027524455669760314841 : Int) * 889800789721826510192526113982127154966761 + (-193552033603989050347164248157403976574570 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082F03LogArgument.num = (889800789721826510192526113982127154966761 : Int) ∧ q11EdgeS005G013082F03LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (9876356202037191299027524455669760314841) (-193552033603989050347164248157403976574570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 889800789721826510192526113982127154966761 := by decide +kernel
  have hInt6 : (889800789721826510192526113982127154966761 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 889800789721826510192526113982127154966761 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (726460115929518941089573063759104400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (889800789721826510192526113982127154966761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F03LogArgument / pow2z (4 : Int)) = N3.frac (889800789721826510192526113982127154966761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (726460115929518941089573063759104400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (889800789721826510192526113982127154966761 : Int) * 3 ≤ (4 : Int) * 726460115929518941089573063759104400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (726460115929518941089573063759104400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 726460115929518941089573063759104400000000 ≤ (889800789721826510192526113982127154966761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 889800789721826510192526113982127154966761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G013082F03LogDown_exact : rdn (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK) = q11EdgeS005G013082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogArgument = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (726460115929518941089573063759104400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (889800789721826510192526113982127154966761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK) = N3.frac (889800789721826510192526113982127154966761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (726460115929518941089573063759104400000000 : Nat) := by decide +kernel
  have hInt17 : (1346730939869 : Int) * 726460115929518941089573063759104400000000 ≤ (889800789721826510192526113982127154966761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (889800789721826510192526113982127154966761 : Int) * 1099511627776 < ((1346730939869 : Int)+1) * 726460115929518941089573063759104400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK)) = N3.frac (1346730939869) 1099511627776 := root129_rdn_cert (1346730939869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F03LogDown = N3.frac (1346730939869) (1099511627776) := by simp only [q11EdgeS005G013082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1346730939869 : Int) * 1099511627776 = (1346730939869 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK)) = q11EdgeS005G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F03LogUp_exact : rup (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK) = q11EdgeS005G013082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogArgument = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (726460115929518941089573063759104400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (889800789721826510192526113982127154966761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (889800789721826510192526113982127154966761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK) = N3.frac (889800789721826510192526113982127154966761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (726460115929518941089573063759104400000000 : Nat) := by decide +kernel
  have hInt17 : ((1346730939870 : Int)-1) * 726460115929518941089573063759104400000000 < (889800789721826510192526113982127154966761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (889800789721826510192526113982127154966761 : Int) * 1099511627776 ≤ (1346730939870 : Int) * 726460115929518941089573063759104400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK)) = N3.frac (1346730939870) 1099511627776 := root129_rup_cert (1346730939870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F03LogUp = N3.frac (673365469935) (549755813888) := by simp only [q11EdgeS005G013082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1346730939870 : Int) * 549755813888 = (673365469935 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082F03LogArgument / pow2z q11EdgeS005G013082F03LogK)) = q11EdgeS005G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F03LogY_exact : logCoordinate q11EdgeS005G013082F03LogDown = q11EdgeS005G013082F03LogY := by
  have hBridge1 : q11EdgeS005G013082F03LogDown = N3.frac (1346730939869) (1099511627776) := by simp only [q11EdgeS005G013082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1346730939869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (247219312093 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082F03LogDown - (1 : Rat)) = N3.frac (247219312093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1346730939869 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2446242567645 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F03LogDown + (1 : Rat)) = N3.frac (2446242567645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (247219312093 : Int) * 1099511627776 * (2446242567645 : Int) = (247219312093 : Int) * 1099511627776 * (2446242567645 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082F03LogDown - (1 : Rat)) / (q11EdgeS005G013082F03LogDown + (1 : Rat))) = N3.frac (247219312093) (2446242567645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082F03LogDown = ((q11EdgeS005G013082F03LogDown - (1 : Rat)) / (q11EdgeS005G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082F03LogDown = N3.frac (247219312093) (2446242567645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (247219312093 : Int) * 2446242567645 = (247219312093 : Int) * 2446242567645 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082F03LogDown = q11EdgeS005G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082F03LogH0 : Rat := ((65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452 : Rat) / 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125)
def q11EdgeS005G013082F03LogH1 : Rat := ((3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623 : Rat) / 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125)
def q11EdgeS005G013082F03LogH2 : Rat := ((369366316109560991459456297011781582164639819909747098588340722690264227552 : Rat) / 1833349779723557620216392234515738143880145285718465289416107574617115828125)
def q11EdgeS005G013082F03LogH3 : Rat := ((44117725594900867362293782595038313024783042823023 : Rat) / 306370039370744069312358693195089032020661487683125)
def q11EdgeS005G013082F03LogH4 : Rat := ((819446743108494464613236 : Rat) / 7313903299704714045478475)
def q11EdgeS005G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F03LogP1 : Rat := ((61117388271736136040649 : Rat) / 5984102699758402400846025)
def q11EdgeS005G013082F03LogP2 : Rat := ((3735335149158149793874785039926100386180341201 : Rat) / 35809485121255800309236730373451964781635758300625)
def q11EdgeS005G013082F03LogP3 : Rat := ((228293928636162054563422177076619154180474132730612759719184025479449 : Rat) / 214287636591065176388928962475865497336640358070989449412272313916286265625)
def q11EdgeS005G013082F03LogP4 : Rat := ((13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401 : Rat) / 1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625)
def q11EdgeS005G013082F03LogP5 : Rat := ((852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249 : Rat) / 7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625)
def q11EdgeS005G013082F03LogP6 : Rat := ((52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601 : Rat) / 45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625)
theorem q11EdgeS005G013082F03LogH6_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 6 0 = q11EdgeS005G013082F03LogH6 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082F03LogH5_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 5 1 = q11EdgeS005G013082F03LogH5 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5984102699758402400846025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH6)) = q11EdgeS005G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 5 0 q11EdgeS005G013082F03LogH6 q11EdgeS005G013082F03LogH5 q11EdgeS005G013082F03LogH6_exact hBridge32
theorem q11EdgeS005G013082F03LogH4_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 4 2 = q11EdgeS005G013082F03LogH4 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH4 = N3.frac (819446743108494464613236) (7313903299704714045478475) := by simp only [q11EdgeS005G013082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65825129697342426409306275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (1 : Int) * (65825129697342426409306275 : Int) = (61117388271736136040649 : Int) * 5984102699758402400846025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH5) = N3.frac (61117388271736136040649) (65825129697342426409306275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65825129697342426409306275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7313903299704714045478475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65825129697342426409306275 + (61117388271736136040649 : Int) * 9) * (7313903299704714045478475 : Int) = (819446743108494464613236 : Int) * 9 * 65825129697342426409306275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH5)) = N3.frac (819446743108494464613236) (7313903299704714045478475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7313903299704714045478475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7313903299704714045478475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (819446743108494464613236 : Int) * 7313903299704714045478475 = (819446743108494464613236 : Int) * 7313903299704714045478475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH5)) = q11EdgeS005G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 4 1 q11EdgeS005G013082F03LogH5 q11EdgeS005G013082F03LogH4 q11EdgeS005G013082F03LogH5_exact hBridge32
theorem q11EdgeS005G013082F03LogH3_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 3 3 = q11EdgeS005G013082F03LogH3 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH3 = N3.frac (44117725594900867362293782595038313024783042823023) (306370039370744069312358693195089032020661487683125) := by simp only [q11EdgeS005G013082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH4 = N3.frac (819446743108494464613236) (7313903299704714045478475) := by simp only [q11EdgeS005G013082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7313903299704714045478475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43767148481534867044622670456441290288665926811875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (819446743108494464613236 : Int) * (43767148481534867044622670456441290288665926811875 : Int) = (50082444766571473953016019799574676588159430164 : Int) * 5984102699758402400846025 * 7313903299704714045478475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH4) = N3.frac (50082444766571473953016019799574676588159430164) (43767148481534867044622670456441290288665926811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43767148481534867044622670456441290288665926811875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (306370039370744069312358693195089032020661487683125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43767148481534867044622670456441290288665926811875 + (50082444766571473953016019799574676588159430164 : Int) * 7) * (306370039370744069312358693195089032020661487683125 : Int) = (44117725594900867362293782595038313024783042823023 : Int) * 7 * 43767148481534867044622670456441290288665926811875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH4)) = N3.frac (44117725594900867362293782595038313024783042823023) (306370039370744069312358693195089032020661487683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306370039370744069312358693195089032020661487683125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (306370039370744069312358693195089032020661487683125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44117725594900867362293782595038313024783042823023 : Int) * 306370039370744069312358693195089032020661487683125 = (44117725594900867362293782595038313024783042823023 : Int) * 306370039370744069312358693195089032020661487683125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH4)) = q11EdgeS005G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 3 2 q11EdgeS005G013082F03LogH4 q11EdgeS005G013082F03LogH3 q11EdgeS005G013082F03LogH4_exact hBridge32
theorem q11EdgeS005G013082F03LogH2_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 2 4 = q11EdgeS005G013082F03LogH2 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH2 = N3.frac (369366316109560991459456297011781582164639819909747098588340722690264227552) (1833349779723557620216392234515738143880145285718465289416107574617115828125) := by simp only [q11EdgeS005G013082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH3 = N3.frac (44117725594900867362293782595038313024783042823023) (306370039370744069312358693195089032020661487683125) := by simp only [q11EdgeS005G013082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (306370039370744069312358693195089032020661487683125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (44117725594900867362293782595038313024783042823023 : Int) * (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) = (2696360164849467416177850108633953388610762766054040705119207766841061927 : Int) * 5984102699758402400846025 * 306370039370744069312358693195089032020661487683125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH3) = N3.frac (2696360164849467416177850108633953388610762766054040705119207766841061927) (1833349779723557620216392234515738143880145285718465289416107574617115828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1833349779723557620216392234515738143880145285718465289416107574617115828125 + (2696360164849467416177850108633953388610762766054040705119207766841061927 : Int) * 5) * (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) = (369366316109560991459456297011781582164639819909747098588340722690264227552 : Int) * 5 * 1833349779723557620216392234515738143880145285718465289416107574617115828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH3)) = N3.frac (369366316109560991459456297011781582164639819909747098588340722690264227552) (1833349779723557620216392234515738143880145285718465289416107574617115828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (369366316109560991459456297011781582164639819909747098588340722690264227552 : Int) * 1833349779723557620216392234515738143880145285718465289416107574617115828125 = (369366316109560991459456297011781582164639819909747098588340722690264227552 : Int) * 1833349779723557620216392234515738143880145285718465289416107574617115828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH3)) = q11EdgeS005G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 2 3 q11EdgeS005G013082F03LogH3 q11EdgeS005G013082F03LogH2 q11EdgeS005G013082F03LogH3_exact hBridge32
theorem q11EdgeS005G013082F03LogH1_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 1 5 = q11EdgeS005G013082F03LogH1 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH1 = N3.frac (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623) (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125) := by simp only [q11EdgeS005G013082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH2 = N3.frac (369366316109560991459456297011781582164639819909747098588340722690264227552) (1833349779723557620216392234515738143880145285718465289416107574617115828125) := by simp only [q11EdgeS005G013082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1833349779723557620216392234515738143880145285718465289416107574617115828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (369366316109560991459456297011781582164639819909747098588340722690264227552 : Int) * (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) = (22574704556168865147873304632571495081095484384291788433718861571979355063633262226641769657761248 : Int) * 5984102699758402400846025 * 1833349779723557620216392234515738143880145285718465289416107574617115828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH2) = N3.frac (22574704556168865147873304632571495081095484384291788433718861571979355063633262226641769657761248) (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 + (22574704556168865147873304632571495081095484384291788433718861571979355063633262226641769657761248 : Int) * 3) * (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) = (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623 : Int) * 3 * 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH2)) = N3.frac (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623) (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623 : Int) * 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 = (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623 : Int) * 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH2)) = q11EdgeS005G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 1 4 q11EdgeS005G013082F03LogH2 q11EdgeS005G013082F03LogH1 q11EdgeS005G013082F03LogH2_exact hBridge32
theorem q11EdgeS005G013082F03LogH0_exact : hsum (q11EdgeS005G013082F03LogY ^ 2) 0 6 = q11EdgeS005G013082F03LogH0 := by
  have hBridge1 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge8 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F03LogH0 = N3.frac (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452) (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125) := by simp only [q11EdgeS005G013082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F03LogH1 = N3.frac (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623) (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125) := by simp only [q11EdgeS005G013082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61117388271736136040649 : Int) * (3679559160037906699665142277202335765218462025409764839349223923738799987865131510666119409154245623 : Int) * (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) = (224885045852860026952910751022877835201025627811300269843212763030327044102995319463783564930594586723437545451643658329327 : Int) * 5984102699758402400846025 * 10970953366445213503551806917709292810412099623076419152746515186500461898404494745318432918489453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH1) = N3.frac (224885045852860026952910751022877835201025627811300269843212763030327044102995319463783564930594586723437545451643658329327) (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 + (224885045852860026952910751022877835201025627811300269843212763030327044102995319463783564930594586723437545451643658329327 : Int) * 1) * (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) = (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452 : Int) * 1 * 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH1)) = N3.frac (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452) (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452 : Int) * 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 = (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452 : Int) * 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F03LogY ^ 2) * q11EdgeS005G013082F03LogH1)) = q11EdgeS005G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 0 5 q11EdgeS005G013082F03LogH1 q11EdgeS005G013082F03LogH0 q11EdgeS005G013082F03LogH1_exact hBridge32
theorem q11EdgeS005G013082F03LogP0_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F03LogP0 := by
  have hBridge1 : q11EdgeS005G013082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F03LogP1_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F03LogP1 := by
  have hBridge1 : q11EdgeS005G013082F03LogP1 = N3.frac (61117388271736136040649) (5984102699758402400846025) := by simp only [q11EdgeS005G013082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61117388271736136040649 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 1 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP0 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61117388271736136040649 : Int) * 5984102699758402400846025 = (61117388271736136040649 : Int) * 5984102699758402400846025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP0 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 0 q11EdgeS005G013082F03LogP0 q11EdgeS005G013082F03LogP1 q11EdgeS005G013082F03LogP0_exact hBridge19
theorem q11EdgeS005G013082F03LogP2_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F03LogP2 := by
  have hBridge1 : q11EdgeS005G013082F03LogP2 = N3.frac (3735335149158149793874785039926100386180341201) (35809485121255800309236730373451964781635758300625) := by simp only [q11EdgeS005G013082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP1 = N3.frac (61117388271736136040649) (5984102699758402400846025) := by simp only [q11EdgeS005G013082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35809485121255800309236730373451964781635758300625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61117388271736136040649 : Int) * (61117388271736136040649 : Int) * (35809485121255800309236730373451964781635758300625 : Int) = (3735335149158149793874785039926100386180341201 : Int) * 5984102699758402400846025 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP1 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (3735335149158149793874785039926100386180341201) (35809485121255800309236730373451964781635758300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35809485121255800309236730373451964781635758300625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35809485121255800309236730373451964781635758300625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3735335149158149793874785039926100386180341201 : Int) * 35809485121255800309236730373451964781635758300625 = (3735335149158149793874785039926100386180341201 : Int) * 35809485121255800309236730373451964781635758300625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP1 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 1 q11EdgeS005G013082F03LogP1 q11EdgeS005G013082F03LogP2 q11EdgeS005G013082F03LogP1_exact hBridge19
theorem q11EdgeS005G013082F03LogP3_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F03LogP3 := by
  have hBridge1 : q11EdgeS005G013082F03LogP3 = N3.frac (228293928636162054563422177076619154180474132730612759719184025479449) (214287636591065176388928962475865497336640358070989449412272313916286265625) := by simp only [q11EdgeS005G013082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP2 = N3.frac (3735335149158149793874785039926100386180341201) (35809485121255800309236730373451964781635758300625) := by simp only [q11EdgeS005G013082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (35809485121255800309236730373451964781635758300625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214287636591065176388928962475865497336640358070989449412272313916286265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3735335149158149793874785039926100386180341201 : Int) * (61117388271736136040649 : Int) * (214287636591065176388928962475865497336640358070989449412272313916286265625 : Int) = (228293928636162054563422177076619154180474132730612759719184025479449 : Int) * 35809485121255800309236730373451964781635758300625 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP2 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (228293928636162054563422177076619154180474132730612759719184025479449) (214287636591065176388928962475865497336640358070989449412272313916286265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214287636591065176388928962475865497336640358070989449412272313916286265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (214287636591065176388928962475865497336640358070989449412272313916286265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (228293928636162054563422177076619154180474132730612759719184025479449 : Int) * 214287636591065176388928962475865497336640358070989449412272313916286265625 = (228293928636162054563422177076619154180474132730612759719184025479449 : Int) * 214287636591065176388928962475865497336640358070989449412272313916286265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP2 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 2 q11EdgeS005G013082F03LogP2 q11EdgeS005G013082F03LogP3 q11EdgeS005G013082F03LogP2_exact hBridge19
theorem q11EdgeS005G013082F03LogP4_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F03LogP4 := by
  have hBridge1 : q11EdgeS005G013082F03LogP4 = N3.frac (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401) (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625) := by simp only [q11EdgeS005G013082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP3 = N3.frac (228293928636162054563422177076619154180474132730612759719184025479449) (214287636591065176388928962475865497336640358070989449412272313916286265625) := by simp only [q11EdgeS005G013082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (214287636591065176388928962475865497336640358070989449412272313916286265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (228293928636162054563422177076619154180474132730612759719184025479449 : Int) * (61117388271736136040649 : Int) * (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 : Int) = (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401 : Int) * 214287636591065176388928962475865497336640358070989449412272313916286265625 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP3 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401) (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401 : Int) * 1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 = (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401 : Int) * 1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP3 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 3 q11EdgeS005G013082F03LogP3 q11EdgeS005G013082F03LogP4 q11EdgeS005G013082F03LogP3_exact hBridge19
theorem q11EdgeS005G013082F03LogP5_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F03LogP5 := by
  have hBridge1 : q11EdgeS005G013082F03LogP5 = N3.frac (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249) (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625) := by simp only [q11EdgeS005G013082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP4 = N3.frac (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401) (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625) := by simp only [q11EdgeS005G013082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13952728676536337168760190286213299265736672570638138987958074388383560785748130120778122401 : Int) * (61117388271736136040649 : Int) * (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 : Int) = (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249 : Int) * 1282319224649440539376185224147839419398816839060880160710631645175378663449876009193063587875390625 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP4 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249) (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249 : Int) * 7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 = (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249 : Int) * 7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP4 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 4 q11EdgeS005G013082F03LogP4 q11EdgeS005G013082F03LogP5 q11EdgeS005G013082F03LogP4_exact hBridge19
theorem q11EdgeS005G013082F03LogP6_exact : (q11EdgeS005G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F03LogP6 := by
  have hBridge1 : q11EdgeS005G013082F03LogP6 = N3.frac (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601) (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625) := by simp only [q11EdgeS005G013082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F03LogP5 = N3.frac (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249) (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625) := by simp only [q11EdgeS005G013082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge10 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge9.trans hBridge8
  have hInt11 : (7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (852754335974058392627480622480928850557412312555853547820285906270248153385573198519807479318744623862292433478249 : Int) * (61117388271736136040649 : Int) * (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 : Int) = (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601 : Int) * 7673529934176818439146194761901242153807049278777206687725113862150603671479583414706238607103371553816665647869777353515625 * 5984102699758402400846025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F03LogP5 * (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601) (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601 : Int) * 45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 = (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601 : Int) * 45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F03LogP5 * (q11EdgeS005G013082F03LogY ^ 2)) = q11EdgeS005G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03LogY ^ 2) 5 q11EdgeS005G013082F03LogP5 q11EdgeS005G013082F03LogP6 q11EdgeS005G013082F03LogP5_exact hBridge19
def q11EdgeS005G013082F03LogPositive : QI := ⟨((3271489916061 : Rat) / 1099511627776), ((102234059877 : Rat) / 34359738368)⟩
theorem q11EdgeS005G013082F03LogPositive_exact : logPos q11EdgeS005G013082F03LogArgument q11EdgeS005G013082F03LogK = q11EdgeS005G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082F03LogArgument q11EdgeS005G013082F03LogK q11EdgeS005G013082F03LogDown q11EdgeS005G013082F03LogUp q11EdgeS005G013082F03LogY q11EdgeS005G013082F03LogH0 q11EdgeS005G013082F03LogP6 q11EdgeS005G013082F03LogPositive
    q11EdgeS005G013082F03LogDown_exact q11EdgeS005G013082F03LogUp_exact q11EdgeS005G013082F03LogY_exact q11EdgeS005G013082F03LogH0_exact q11EdgeS005G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03LogDown = N3.frac (1346730939869) (1099511627776) := by simp only [q11EdgeS005G013082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F03LogUp = N3.frac (673365469935) (549755813888) := by simp only [q11EdgeS005G013082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F03LogY = N3.frac (247219312093) (2446242567645) := by simp only [q11EdgeS005G013082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082F03LogH0 = N3.frac (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452) (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125) := by simp only [q11EdgeS005G013082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F03LogP6 = N3.frac (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601) (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625) := by simp only [q11EdgeS005G013082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1346730939869 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2446242567645 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2446242567645 ≤ (247219312093 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (247219312093 : Int) * (65876196704921195561870354825066838484439113901794068598158075805874380677872764534172713870148328991599354755004183238407452 : Int) * (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) = (16285868032693771274580713740302847162869376423744002797384292347600810999556115874718345913828989621176640858394802729536411300284917036 : Int) * 2446242567645 * 65651311659068335534917444074043960649238088273982768328314863042844053633769769214708930305217734404875917209552539580078125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0) = N3.frac (16285868032693771274580713740302847162869376423744002797384292347600810999556115874718345913828989621176640858394802729536411300284917036) (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16285868032693771274580713740302847162869376423744002797384292347600810999556115874718345913828989621176640858394802729536411300284917036 : Int) * (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) = (32571736065387542549161427480605694325738752847488005594768584695201621999112231749436691827657979242353281716789605459072822600569834072 : Int) * 1 * 160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) = N3.frac (32571736065387542549161427480605694325738752847488005594768584695201621999112231749436691827657979242353281716789605459072822600569834072) (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (112329480174957345469565755809441672329250332340707604699320910690275442805337200632787766287558418873251385481785237732160773274459625554409915314084093017578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (247219312093 : Int) * (52118117852133052966370107520620422529668183947073317772369148364108994697231797542446395696729259690113015912294725884406748434321343601 : Int) * (112329480174957345469565755809441672329250332340707604699320910690275442805337200632787766287558418873251385481785237732160773274459625554409915314084093017578125 : Int) = (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 2446242567645 * 45919191195784415089971250621447556422321326750222619662814215515922004556291210876464130824782207500220832206679036567861667288282801823008056640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) = N3.frac (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893) (112329480174957345469565755809441672329250332340707604699320910690275442805337200632787766287558418873251385481785237732160773274459625554409915314084093017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2446242567645 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (247219312093 : Int) * (247219312093 : Int) * (5984102699758402400846025 : Int) = (61117388271736136040649 : Int) * 2446242567645 * 2446242567645 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) = N3.frac (61117388271736136040649) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082F03LogY ^ 2) = (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogY) := pow_two q11EdgeS005G013082F03LogY
  have hBridge38 : (q11EdgeS005G013082F03LogY ^ 2) = N3.frac (61117388271736136040649) (5984102699758402400846025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5984102699758402400846025 - (61117388271736136040649 : Int) * 1) * (5984102699758402400846025 : Int) = (5922985311486666264805376 : Int) * 1 * 5984102699758402400846025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2)) = N3.frac (5922985311486666264805376) (5984102699758402400846025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (112329480174957345469565755809441672329250332340707604699320910690275442805337200632787766287558418873251385481785237732160773274459625554409915314084093017578125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5984102699758402400846025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (111182226392950507814178548579212069572129799540870917662011313477065763503519213067508939190099792891754885142638757581053787182166837309384818478284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5922985311486666264805376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 5984102699758402400846025 * (111182226392950507814178548579212069572129799540870917662011313477065763503519213067508939190099792891754885142638757581053787182166837309384818478284800000000000 : Int) = (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 112329480174957345469565755809441672329250332340707604699320910690275442805337200632787766287558418873251385481785237732160773274459625554409915314084093017578125 * (5922985311486666264805376 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))) = N3.frac (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893) (111182226392950507814178548579212069572129799540870917662011313477065763503519213067508939190099792891754885142638757581053787182166837309384818478284800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (111182226392950507814178548579212069572129799540870917662011313477065763503519213067508939190099792891754885142638757581053787182166837309384818478284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * (55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 : Int) = (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 1 * 111182226392950507814178548579212069572129799540870917662011313477065763503519213067508939190099792891754885142638757581053787182166837309384818478284800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2)))) = N3.frac (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893) (55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G013082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G013082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((673365469935 : Int) * 1099511627776 - (1346730939869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1346730939869 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1346730939869 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1346730939869 : Int) = (1 : Int) * 1099511627776 * (1346730939869 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) / q11EdgeS005G013082F03LogDown) = N3.frac (1) (1346730939869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((32571736065387542549161427480605694325738752847488005594768584695201621999112231749436691827657979242353281716789605459072822600569834072 : Int) * 55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 - (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625) * (611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000 : Int) = (124021230611586714808909584186926996201757851281730422011836902571291348146743476983001555695708207260897962046393132646381166234863249862348456075586621878017009 : Int) * 160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 * 55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) = N3.frac (124021230611586714808909584186926996201757851281730422011836902571291348146743476983001555695708207260897962046393132646381166234863249862348456075586621878017009) (611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((124021230611586714808909584186926996201757851281730422011836902571291348146743476983001555695708207260897962046393132646381166234863249862348456075586621878017009 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000) * (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Int) = (17768217374706179008536457849232972620472652784778975800415972515715611247200537287134433319155310193620017360198719033238083701110105483083998203322185863529564067303273 : Int) * 611502245161227792977982017185666382646713897474790047141062224123861699269355671871299165545548860904651868284513166695795829501917605201616501630566400000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogK : Rat) * L2.lo)) = N3.frac (17768217374706179008536457849232972620472652784778975800415972515715611247200537287134433319155310193620017360198719033238083701110105483083998203322185863529564067303273) (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((32571736065387542549161427480605694325738752847488005594768584695201621999112231749436691827657979242353281716789605459072822600569834072 : Int) * 55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 + (12884605242986236047053951044486226670351567318944051140320292021431281959923429799809445912472683030654894147263064954215037383339827356346707466893 : Int) * 160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625) * (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) = (24804246122374035224851056275992436624947309653695631298570734339275678914242993037223974230260803014194472214613508063524190732771196136956386455485249888457731 : Int) * 160599033202141449967452842944789987797197522272278773445942134925943355404393052724568648971147184151373319722320247943900802589697265625 * 55591113196475253907089274289606034786064899770435458831005656738532881751759606533754469595049896445877442571319378790526893591083418654692409239142400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) = N3.frac (24804246122374035224851056275992436624947309653695631298570734339275678914242993037223974230260803014194472214613508063524190732771196136956386455485249888457731) (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1346730939869 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((24804246122374035224851056275992436624947309653695631298570734339275678914242993037223974230260803014194472214613508063524190732771196136956386455485249888457731 : Int) * 1346730939869 + (1 : Int) * 122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000) * (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) = (24804246122464848055693230318148118592838778468040332693917093495632913488736076317179259911934086808660729854210033650471831131698468171086571477826369888457731 : Int) * 122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 * 1346730939869 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) / q11EdgeS005G013082F03LogDown)) = N3.frac (24804246122464848055693230318148118592838778468040332693917093495632913488736076317179259911934086808660729854210033650471831131698468171086571477826369888457731) (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((24804246122464848055693230318148118592838778468040332693917093495632913488736076317179259911934086808660729854210033650471831131698468171086571477826369888457731 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000) * (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Int) = (17768217374713381405723983009237450237019019670786924110848935606504404015613634489276915649829525520474420523156133398956800467680097120387392584489694632915092504866967 : Int) * 122300449032245558595596403437133276529342779494958009428212444824772339853871134374259833109109772180930373656902633339159165900383521040323300326113280000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) / q11EdgeS005G013082F03LogDown)) + ((q11EdgeS005G013082F03LogK : Rat) * L2.hi)) = N3.frac (17768217374713381405723983009237450237019019670786924110848935606504404015613634489276915649829525520474420523156133398956800467680097120387392584489694632915092504866967) (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3271489916061 : Int) * 5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 ≤ (17768217374706179008536457849232972620472652784778975800415972515715611247200537287134433319155310193620017360198719033238083701110105483083998203322185863529564067303273 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (17768217374706179008536457849232972620472652784778975800415972515715611247200537287134433319155310193620017360198719033238083701110105483083998203322185863529564067303273 : Int) * 1099511627776 < ((3271489916061 : Int)+1) * 5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogK : Rat) * L2.lo))) = N3.frac (3271489916061) 1099511627776 := root129_rdn_cert (3271489916061 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3271489916064 : Int)-1) * 5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 < (17768217374713381405723983009237450237019019670786924110848935606504404015613634489276915649829525520474420523156133398956800467680097120387392584489694632915092504866967 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (17768217374713381405723983009237450237019019670786924110848935606504404015613634489276915649829525520474420523156133398956800467680097120387392584489694632915092504866967 : Int) * 1099511627776 ≤ (3271489916064 : Int) * 5971701612902615165800605636578773268034315405027246554111935782459586906927301483118155913530750594771990901215948893513631147479664113297036148736000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) / q11EdgeS005G013082F03LogDown)) + ((q11EdgeS005G013082F03LogK : Rat) * L2.hi))) = N3.frac (3271489916064) 1099511627776 := root129_rup_cert (3271489916064 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082F03LogPositive.lo = N3.frac (3271489916061) (1099511627776) := by simp only [q11EdgeS005G013082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082F03LogPositive.hi = N3.frac (102234059877) (34359738368) := by simp only [q11EdgeS005G013082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3271489916061 : Int) * 1099511627776 = (3271489916061 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogK : Rat) * L2.lo))) = q11EdgeS005G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3271489916064 : Int) * 34359738368 = (102234059877 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082F03LogY * q11EdgeS005G013082F03LogP6) / ((1 : Rat) - (q11EdgeS005G013082F03LogY ^ 2))))) + ((q11EdgeS005G013082F03LogUp - q11EdgeS005G013082F03LogDown) / q11EdgeS005G013082F03LogDown)) + ((q11EdgeS005G013082F03LogK : Rat) * L2.hi))) = q11EdgeS005G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082F03LogValue : QI := ⟨((3271489916061 : Rat) / 1099511627776), ((102234059877 : Rat) / 34359738368)⟩
theorem q11EdgeS005G013082F03LogValue_exact : logI q11EdgeS005G013082F03LogArgument = q11EdgeS005G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082F03LogArgument q11EdgeS005G013082F03LogK q11EdgeS005G013082F03LogPositive q11EdgeS005G013082F03LogValue q11EdgeS005G013082F03LogK_exact q11EdgeS005G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03LogArgument = N3.frac (889800789721826510192526113982127154966761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (889800789721826510192526113982127154966761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F03LogPositive.lo = N3.frac (3271489916061) (1099511627776) := by simp only [q11EdgeS005G013082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082F03LogPositive.hi = N3.frac (102234059877) (34359738368) := by simp only [q11EdgeS005G013082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082F03LogValue.lo = N3.frac (3271489916061) (1099511627776) := by simp only [q11EdgeS005G013082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082F03LogValue.hi = N3.frac (102234059877) (34359738368) := by simp only [q11EdgeS005G013082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3271489916061 : Int) * 1099511627776 = (3271489916061 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F03LogPositive.lo = q11EdgeS005G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102234059877 : Int) * 34359738368 = (102234059877 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082F03LogPositive.hi = q11EdgeS005G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082F03AtanMagnitude : Rat := ((913515032114025707181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082F03AtanReduced : Rat := ((235140544831250000000 : Rat) / 913515032114025707181)
def q11EdgeS005G013082F03AtanRatio : Rat := ((27047147210974292819 : Rat) / 3889200673287352828724)
def q11EdgeS005G013082F03AtanDown : Rat := ((7646469121 : Rat) / 1099511627776)
def q11EdgeS005G013082F03AtanUp : Rat := ((3823234561 : Rat) / 549755813888)
def q11EdgeS005G013082F03AtanIndex : Nat := 1
theorem q11EdgeS005G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082F03AtanArgument = q11EdgeS005G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082F03AtanArgument = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (913515032114025707181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082F03AtanMagnitude = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (913515032114025707181 : Int) * 235140544831250000000 = (913515032114025707181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F03AtanArgument = q11EdgeS005G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082F03AtanMagnitude = q11EdgeS005G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G013082F03AtanMagnitude = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (913515032114025707181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (913515032114025707181 : Int) = (235140544831250000000 : Int) * 1 * (913515032114025707181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082F03AtanMagnitude) = N3.frac (235140544831250000000) (913515032114025707181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082F03AtanReduced = N3.frac (235140544831250000000) (913515032114025707181) := by simp only [q11EdgeS005G013082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 913515032114025707181 = (235140544831250000000 : Int) * 913515032114025707181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082F03AtanMagnitude) = q11EdgeS005G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082F03AtanIndex_exact : atIdx q11EdgeS005G013082F03AtanReduced = q11EdgeS005G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G013082F03AtanReduced = N3.frac (235140544831250000000) (913515032114025707181) := by simp only [q11EdgeS005G013082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (913515032114025707181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 913515032114025707181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (913515032114025707181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (235140544831250000000 : Int) * 8 < (3 : Int) * 913515032114025707181 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082F03AtanIndex]
theorem q11EdgeS005G013082F03AtanRatio_exact : (q11EdgeS005G013082F03AtanReduced - (q11EdgeS005G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082F03AtanReduced * ((q11EdgeS005G013082F03AtanIndex : Rat) / 4)) = q11EdgeS005G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G013082F03AtanReduced = N3.frac (235140544831250000000) (913515032114025707181) := by simp only [q11EdgeS005G013082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3654060128456102828724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 4 - (1 : Int) * 913515032114025707181) * (3654060128456102828724 : Int) = (27047147210974292819 : Int) * 913515032114025707181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082F03AtanReduced - ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (27047147210974292819) (3654060128456102828724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (1 : Int) * (913515032114025707181 : Int) = (58785136207812500000 : Int) * 913515032114025707181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F03AtanReduced * ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (58785136207812500000) (913515032114025707181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 913515032114025707181 + (58785136207812500000 : Int) * 1) * (913515032114025707181 : Int) = (972300168321838207181 : Int) * 1 * 913515032114025707181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082F03AtanReduced * ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (972300168321838207181) (913515032114025707181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3654060128456102828724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (913515032114025707181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3889200673287352828724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (972300168321838207181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (27047147210974292819 : Int) * 913515032114025707181 * (3889200673287352828724 : Int) = (27047147210974292819 : Int) * 3654060128456102828724 * (972300168321838207181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082F03AtanReduced - ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F03AtanReduced * ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27047147210974292819) (3889200673287352828724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082F03AtanRatio = N3.frac (27047147210974292819) (3889200673287352828724) := by simp only [q11EdgeS005G013082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3889200673287352828724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3889200673287352828724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (27047147210974292819 : Int) * 3889200673287352828724 = (27047147210974292819 : Int) * 3889200673287352828724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082F03AtanReduced - ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F03AtanReduced * ((q11EdgeS005G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082F03AtanDown_exact : rdn q11EdgeS005G013082F03AtanRatio = q11EdgeS005G013082F03AtanDown := by
  have hBridge1 : q11EdgeS005G013082F03AtanRatio = N3.frac (27047147210974292819) (3889200673287352828724) := by simp only [q11EdgeS005G013082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3889200673287352828724 : Nat) := by decide +kernel
  have hInt3 : (7646469121 : Int) * 3889200673287352828724 ≤ (27047147210974292819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27047147210974292819 : Int) * 1099511627776 < ((7646469121 : Int)+1) * 3889200673287352828724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082F03AtanRatio) = N3.frac (7646469121) 1099511627776 := root129_rdn_cert (7646469121 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7646469121 : Int) * 1099511627776 = (7646469121 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082F03AtanRatio) = q11EdgeS005G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082F03AtanUp_exact : rup q11EdgeS005G013082F03AtanRatio = q11EdgeS005G013082F03AtanUp := by
  have hBridge1 : q11EdgeS005G013082F03AtanRatio = N3.frac (27047147210974292819) (3889200673287352828724) := by simp only [q11EdgeS005G013082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3889200673287352828724 : Nat) := by decide +kernel
  have hInt3 : ((7646469122 : Int)-1) * 3889200673287352828724 < (27047147210974292819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27047147210974292819 : Int) * 1099511627776 ≤ (7646469122 : Int) * 3889200673287352828724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082F03AtanRatio) = N3.frac (7646469122) 1099511627776 := root129_rup_cert (7646469122 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F03AtanUp = N3.frac (3823234561) (549755813888) := by simp only [q11EdgeS005G013082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7646469122 : Int) * 549755813888 = (3823234561 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082F03AtanRatio) = q11EdgeS005G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082F03AtanH0 : Rat := ((8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G013082F03AtanH1 : Rat := ((2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G013082F03AtanH2 : Rat := ((1224382718844504177475698152144459010736714789769264515762218893356404164293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G013082F03AtanH3 : Rat := ((144683219637953222226135969108011725124742400479295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G013082F03AtanH4 : Rat := ((13297657799350755263154167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F03AtanP1 : Rat := ((58468490018406512641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082F03AtanP2 : Rat := ((3418564325032502000909163887603292794881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082F03AtanP3 : Rat := ((199878294115443440377919820486286567334482511712201346590721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082F03AtanP4 : Rat := ((11686582044384925986599426843540952292395801860010377338150169521249328339804161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082F03AtanP5 : Rat := ((683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082F03AtanP6 : Rat := ((39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082F03AtanH6_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 6 0 = q11EdgeS005G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082F03AtanH5_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 5 1 = q11EdgeS005G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-58468490018406512641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH6)) = q11EdgeS005G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 5 0 q11EdgeS005G013082F03AtanH6 q11EdgeS005G013082F03AtanH5 q11EdgeS005G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8561b98d051cef6 : q11EdgeS005G013082F03AtanH4 = N3.frac (13297657799350755263154167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanH4_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 4 2 = q11EdgeS005G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH4 = N3.frac (13297657799350755263154167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8561b98d051cef6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-58468490018406512641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-58468490018406512641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH5) = N3.frac (-58468490018406512641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-58468490018406512641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297657799350755263154167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH5)) = N3.frac (13297657799350755263154167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297657799350755263154167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297657799350755263154167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH5)) = q11EdgeS005G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 4 1 q11EdgeS005G013082F03AtanH5 q11EdgeS005G013082F03AtanH4 q11EdgeS005G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee47aa2f835f7983 : q11EdgeS005G013082F03AtanH3 = N3.frac (144683219637953222226135969108011725124742400479295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanH3_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 3 3 = q11EdgeS005G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH3 = N3.frac (144683219637953222226135969108011725124742400479295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee47aa2f835f7983
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH4 = N3.frac (13297657799350755263154167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8561b98d051cef6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-58468490018406512641 : Int) * (13297657799350755263154167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-777493972309525146975618700041974456417325047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH4) = N3.frac (-777493972309525146975618700041974456417325047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-777493972309525146975618700041974456417325047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683219637953222226135969108011725124742400479295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH4)) = N3.frac (144683219637953222226135969108011725124742400479295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683219637953222226135969108011725124742400479295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683219637953222226135969108011725124742400479295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH4)) = q11EdgeS005G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 3 2 q11EdgeS005G013082F03AtanH4 q11EdgeS005G013082F03AtanH3 q11EdgeS005G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ea1ccbd679008b6 : q11EdgeS005G013082F03AtanH2 = N3.frac (1224382718844504177475698152144459010736714789769264515762218893356404164293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanH2_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 2 4 = q11EdgeS005G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH2 = N3.frac (1224382718844504177475698152144459010736714789769264515762218893356404164293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ea1ccbd679008b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH3 = N3.frac (144683219637953222226135969108011725124742400479295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee47aa2f835f7983
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58468490018406512641 : Int) * (144683219637953222226135969108011725124742400479295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8459409383232585105403174076704146346310153107884443210840827876268095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH3) = N3.frac (-8459409383232585105403174076704146346310153107884443210840827876268095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8459409383232585105403174076704146346310153107884443210840827876268095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224382718844504177475698152144459010736714789769264515762218893356404164293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH3)) = N3.frac (1224382718844504177475698152144459010736714789769264515762218893356404164293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224382718844504177475698152144459010736714789769264515762218893356404164293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224382718844504177475698152144459010736714789769264515762218893356404164293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH3)) = q11EdgeS005G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 2 3 q11EdgeS005G013082F03AtanH3 q11EdgeS005G013082F03AtanH2 q11EdgeS005G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b85bf3d48e954ba3 : q11EdgeS005G013082F03AtanH1 = N3.frac (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanH1_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 1 5 = q11EdgeS005G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH1 = N3.frac (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b85bf3d48e954ba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH2 = N3.frac (1224382718844504177475698152144459010736714789769264515762218893356404164293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ea1ccbd679008b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58468490018406512641 : Int) * (1224382718844504177475698152144459010736714789769264515762218893356404164293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-71587808775469320047529397707760525732416827357708040147897762526670009126697311738364145327813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH2) = N3.frac (-71587808775469320047529397707760525732416827357708040147897762526670009126697311738364145327813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-71587808775469320047529397707760525732416827357708040147897762526670009126697311738364145327813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH2)) = N3.frac (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH2)) = q11EdgeS005G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 1 4 q11EdgeS005G013082F03AtanH2 q11EdgeS005G013082F03AtanH1 q11EdgeS005G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d77dfedacabdad5 : q11EdgeS005G013082F03AtanH0 = N3.frac (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanH0_exact : hsum (-q11EdgeS005G013082F03AtanDown ^ 2) 0 6 = q11EdgeS005G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge8 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (-58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F03AtanH0 = N3.frac (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d77dfedacabdad5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F03AtanH1 = N3.frac (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b85bf3d48e954ba3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58468490018406512641 : Int) * (2466993438679875675846202541228124931840391306494576241248685159272137113267513137964782846266417467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-144241381244928670068782124799542755743022405922512491993065258730533545094482149366406255587681919477737602760118700347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH1) = N3.frac (-144241381244928670068782124799542755743022405922512491993065258730533545094482149366406255587681919477737602760118700347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-144241381244928670068782124799542755743022405922512491993065258730533545094482149366406255587681919477737602760118700347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH1)) = N3.frac (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F03AtanDown ^ 2)) * q11EdgeS005G013082F03AtanH1)) = q11EdgeS005G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F03AtanDown ^ 2) 0 5 q11EdgeS005G013082F03AtanH1 q11EdgeS005G013082F03AtanH0 q11EdgeS005G013082F03AtanH1_exact hBridge33
theorem q11EdgeS005G013082F03AtanP0_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02760d46a04f3ef8 : q11EdgeS005G013082F03AtanP1 = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP1_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP1 = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02760d46a04f3ef8
  have hBridge2 : q11EdgeS005G013082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP0 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58468490018406512641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (58468490018406512641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP0 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 0 q11EdgeS005G013082F03AtanP0 q11EdgeS005G013082F03AtanP1 q11EdgeS005G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56d22562aa7c478c : q11EdgeS005G013082F03AtanP2 = N3.frac (3418564325032502000909163887603292794881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP2_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP2 = N3.frac (3418564325032502000909163887603292794881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56d22562aa7c478c
  have hBridge2 : q11EdgeS005G013082F03AtanP1 = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02760d46a04f3ef8
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58468490018406512641 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3418564325032502000909163887603292794881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP1 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (3418564325032502000909163887603292794881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3418564325032502000909163887603292794881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3418564325032502000909163887603292794881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP1 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 1 q11EdgeS005G013082F03AtanP1 q11EdgeS005G013082F03AtanP2 q11EdgeS005G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a22bb9d6f54af73f : q11EdgeS005G013082F03AtanP3 = N3.frac (199878294115443440377919820486286567334482511712201346590721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP3_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP3 = N3.frac (199878294115443440377919820486286567334482511712201346590721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a22bb9d6f54af73f
  have hBridge2 : q11EdgeS005G013082F03AtanP2 = N3.frac (3418564325032502000909163887603292794881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56d22562aa7c478c
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3418564325032502000909163887603292794881 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (199878294115443440377919820486286567334482511712201346590721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP2 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (199878294115443440377919820486286567334482511712201346590721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199878294115443440377919820486286567334482511712201346590721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (199878294115443440377919820486286567334482511712201346590721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP2 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 2 q11EdgeS005G013082F03AtanP2 q11EdgeS005G013082F03AtanP3 q11EdgeS005G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a1503438e1225d8d : q11EdgeS005G013082F03AtanP4 = N3.frac (11686582044384925986599426843540952292395801860010377338150169521249328339804161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP4_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP4 = N3.frac (11686582044384925986599426843540952292395801860010377338150169521249328339804161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1503438e1225d8d
  have hBridge2 : q11EdgeS005G013082F03AtanP3 = N3.frac (199878294115443440377919820486286567334482511712201346590721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a22bb9d6f54af73f
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199878294115443440377919820486286567334482511712201346590721 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11686582044384925986599426843540952292395801860010377338150169521249328339804161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP3 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (11686582044384925986599426843540952292395801860010377338150169521249328339804161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11686582044384925986599426843540952292395801860010377338150169521249328339804161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11686582044384925986599426843540952292395801860010377338150169521249328339804161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP3 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 3 q11EdgeS005G013082F03AtanP3 q11EdgeS005G013082F03AtanP4 q11EdgeS005G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a240e7577e640468 : q11EdgeS005G013082F03AtanP5 = N3.frac (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP5_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP5 = N3.frac (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a240e7577e640468
  have hBridge2 : q11EdgeS005G013082F03AtanP4 = N3.frac (11686582044384925986599426843540952292395801860010377338150169521249328339804161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1503438e1225d8d
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11686582044384925986599426843540952292395801860010377338150169521249328339804161 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP4 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP4 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 4 q11EdgeS005G013082F03AtanP4 q11EdgeS005G013082F03AtanP5 q11EdgeS005G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cdc075a2e9f4f27e : q11EdgeS005G013082F03AtanP6 = N3.frac (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanP6_exact : (q11EdgeS005G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G013082F03AtanP6 = N3.frac (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cdc075a2e9f4f27e
  have hBridge2 : q11EdgeS005G013082F03AtanP5 = N3.frac (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a240e7577e640468
  have hBridge3 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7646469121 : Int) * (7646469121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (58468490018406512641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F03AtanDown ^ 2) = (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanDown) := pow_two q11EdgeS005G013082F03AtanDown
  have hBridge10 : (q11EdgeS005G013082F03AtanDown ^ 2) = N3.frac (58468490018406512641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (683296805611408821328283485649497480497412284665159402403472128017312168391724869586254832910899201 : Int) * (58468490018406512641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F03AtanP5 * (q11EdgeS005G013082F03AtanDown ^ 2)) = N3.frac (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F03AtanP5 * (q11EdgeS005G013082F03AtanDown ^ 2)) = q11EdgeS005G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F03AtanDown ^ 2) 5 q11EdgeS005G013082F03AtanP5 q11EdgeS005G013082F03AtanP6 q11EdgeS005G013082F03AtanP5_exact hBridge19
def q11EdgeS005G013082F03AtanSeries : QI := ⟨((1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199 : Rat) / (45045 * 2 ^ 520)), ((1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G013082F03AtanShifted : QI := ⟨((3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082F03AtanPositive : QI := ⟨((19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082F03AtanValue : QI := ⟨((1450105591659 : Rat) / 1099511627776), ((1450105591661 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f39a352e5f4fbc75 : q11EdgeS005G013082F03AtanSeries.lo = N3.frac (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e1598c9f8d244fc : q11EdgeS005G013082F03AtanSeries.hi = N3.frac (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanSeries_exact : atser q11EdgeS005G013082F03AtanRatio = q11EdgeS005G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082F03AtanRatio q11EdgeS005G013082F03AtanDown q11EdgeS005G013082F03AtanUp q11EdgeS005G013082F03AtanH0 q11EdgeS005G013082F03AtanP6 q11EdgeS005G013082F03AtanSeries
    q11EdgeS005G013082F03AtanDown_exact q11EdgeS005G013082F03AtanUp_exact q11EdgeS005G013082F03AtanH0_exact q11EdgeS005G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03AtanDown = N3.frac (7646469121) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F03AtanUp = N3.frac (3823234561) (549755813888) := by simp only [q11EdgeS005G013082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F03AtanH0 = N3.frac (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d77dfedacabdad5
  have hBridge7 : q11EdgeS005G013082F03AtanP6 = N3.frac (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cdc075a2e9f4f27e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7646469121 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7646469121 : Int) * (8947351586189893334487691148865636601796687549747336959466241605154613476743260257242354742860089904005926753282809945847493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (68415647618531389424443854724386104453645744469228163412540645075740226380607791201870182154607572674265173119964791631034537399763653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) = N3.frac (68415647618531389424443854724386104453645744469228163412540645075740226380607791201870182154607572674265173119964791631034537399763653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7646469121 : Int) * (39951332458499711845785845901460747332927162661895296053311333074878451851131708314500649287336056846498298969883299841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) = N3.frac (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat)) = N3.frac (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((68415647618531389424443854724386104453645744469228163412540645075740226380607791201870182154607572674265173119964791631034537399763653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) - ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat))) = N3.frac (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((68415647618531389424443854724386104453645744469228163412540645075740226380607791201870182154607572674265173119964791631034537399763653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (305486629986723060616199384664384013274810655836326544606798278156404062907963896530808171310065815026649880052238761207790709761 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1075222757332083263408962978576922246547636787909884908465049203491078426036821222743675573196122278765931797485072697730311104201760747674187533763560361793929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) + ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat))) = N3.frac (1075222757332083263408962978576922246547636787909884908465049203491078426036821222743675573196122278765931797485072697730311104201760747674187533763560361793929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3823234561 : Int) * 1099511627776 - (7646469121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082F03AtanUp - q11EdgeS005G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1075222757332083263408962978576922246547636787909884908465049203491078426036821222743675573196122278765931797485072697730311104201760747674187533763560361793929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) + ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F03AtanUp - q11EdgeS005G013082F03AtanDown)) = N3.frac (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082F03AtanSeries.lo = N3.frac (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39a352e5f4fbc75
  have hBridge52 : q11EdgeS005G013082F03AtanSeries.hi = N3.frac (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1598c9f8d244fc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) - ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat))) = q11EdgeS005G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanH0) + ((q11EdgeS005G013082F03AtanDown * q11EdgeS005G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F03AtanUp - q11EdgeS005G013082F03AtanDown)) = q11EdgeS005G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e25794c92476980 : q11EdgeS005G013082F03AtanShifted.lo = N3.frac (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d3c4494db465d29 : q11EdgeS005G013082F03AtanShifted.hi = N3.frac (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanShifted_exact : atanS q11EdgeS005G013082F03AtanReduced = q11EdgeS005G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082F03AtanReduced q11EdgeS005G013082F03AtanRatio q11EdgeS005G013082F03AtanIndex q11EdgeS005G013082F03AtanSeries q11EdgeS005G013082F03AtanShifted
    q11EdgeS005G013082F03AtanIndex_exact q11EdgeS005G013082F03AtanRatio_exact q11EdgeS005G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F03AtanSeries.lo = N3.frac (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39a352e5f4fbc75
  have hBridge9 : q11EdgeS005G013082F03AtanSeries.hi = N3.frac (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1598c9f8d244fc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1075222757332083263408962976459899900739645977839623172740867991496640581091078268618563505572242122813741994526572070551555006067077078912172918593570743150199 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082F03AtanSeries.lo) = N3.frac (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1075222757472702426857946848639506293763669964152330511801392828981529151283146092718811915554441467178426793325967101842674865530086201738661074575182202771849 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082F03AtanSeries.hi) = N3.frac (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082F03AtanShifted.lo = N3.frac (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e25794c92476980
  have hBridge21 : q11EdgeS005G013082F03AtanShifted.hi = N3.frac (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3c4494db465d29
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082F03AtanSeries.lo) = q11EdgeS005G013082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082F03AtanSeries.hi) = q11EdgeS005G013082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6825f39aa1ab315f : q11EdgeS005G013082F03AtanPositive.lo = N3.frac (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d3991b3b1f8f571 : q11EdgeS005G013082F03AtanPositive.hi = N3.frac (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F03AtanPositive_exact : atanP q11EdgeS005G013082F03AtanMagnitude = q11EdgeS005G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082F03AtanMagnitude q11EdgeS005G013082F03AtanReduced q11EdgeS005G013082F03AtanShifted q11EdgeS005G013082F03AtanPositive
    q11EdgeS005G013082F03AtanReduced_exact q11EdgeS005G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03AtanMagnitude = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (913515032114025707181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082F03AtanShifted.lo = N3.frac (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e25794c92476980
  have hBridge24 : q11EdgeS005G013082F03AtanShifted.hi = N3.frac (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3c4494db465d29
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3714748679234222237290073110593376208863555301465267269536646833871371354210009670997244480851220453426744047289642442627991734291005078251750424158108465810019124871112223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F03AtanShifted.hi) = N3.frac (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3714748679220811748803000291572133141347668641098510000961700759330294335247317273820572384343351995515009895658001984356958240122758010030012532395274041234004854364790003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F03AtanShifted.lo) = N3.frac (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082F03AtanPositive.lo = N3.frac (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6825f39aa1ab315f
  have hBridge46 : q11EdgeS005G013082F03AtanPositive.hi = N3.frac (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3991b3b1f8f571
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F03AtanShifted.hi) = q11EdgeS005G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F03AtanShifted.lo) = q11EdgeS005G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082F03AtanValue_exact : atanI q11EdgeS005G013082F03AtanArgument = q11EdgeS005G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082F03AtanArgument q11EdgeS005G013082F03AtanMagnitude q11EdgeS005G013082F03AtanPositive q11EdgeS005G013082F03AtanValue
    q11EdgeS005G013082F03AtanMagnitude_exact q11EdgeS005G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03AtanArgument = N3.frac (913515032114025707181) (235140544831250000000) := by simp only [q11EdgeS005G013082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (913515032114025707181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F03AtanPositive.lo = N3.frac (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6825f39aa1ab315f
  have hBridge10 : q11EdgeS005G013082F03AtanPositive.hi = N3.frac (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3991b3b1f8f571
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1450105591659 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7604290148953631235212488931242329238468021962160421427008458606121670504351742919895890868462853089228183147912172002770763269469125559070097940743957315272957197164899991552 rfl
  have hInt13 : (19446624299226274692682895517272022248065877512466659288351135492801245799974691981611361466848666898059932778708210651782237481168727017155353347820506478333465794861033789127 : Int) * 1099511627776 < ((1450105591659 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7140697844314539818261924058117591142691842134240563917219027361467364181553113612575799262419182186657985920740422337090255862641815193938620411782386876727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G013082F03AtanPositive.lo) = N3.frac (1450105591659) 1099511627776 := root129_rdn_cert (1450105591659 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1450105591661 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7604290262439631707309408654710702368571928528392209030425931829597586361069219401928082535607055687037326162149492393450860818710902423621856185155917760413317128443444330495 rfl
  have hInt17 : (19446624299239685181243693276259606170849136237780216158831880887824327745658521808625978736786059638634025380994261286432701820680237057076396335243895606674523657129987729721 : Int) * 1099511627776 ≤ (1450105591661 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7140697730828539346165004334649218012587935568008776313801554137991448324835637130543607595274979588848842906503101946410158313400038329386862167370426431586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G013082F03AtanPositive.hi) = N3.frac (1450105591661) 1099511627776 := root129_rup_cert (1450105591661 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082F03AtanValue.lo = N3.frac (1450105591659) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082F03AtanValue.hi = N3.frac (1450105591661) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450105591659 : Int) * 1099511627776 = (1450105591659 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082F03AtanPositive.lo) = q11EdgeS005G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1450105591661 : Int) * 1099511627776 = (1450105591661 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082F03AtanPositive.hi) = q11EdgeS005G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082F03 : EV := ⟨⟨((1949572200405 : Rat) / 549755813888), ((974786100205 : Rat) / 274877906944)⟩, ⟨((3271489916061 : Rat) / 2199023255552), ((102234059877 : Rat) / 68719476736)⟩, ⟨((1450105591659 : Rat) / 1099511627776), ((1450105591661 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082F03AtU_exact : edge q11EdgeS005G013082F03U q11EdgeS005G013082Y = q11EdgeS005G013082F03 := by
  refine q11Edge082_exact q11EdgeS005G013082F03U q11EdgeS005G013082Y q11EdgeS005G013082F03LogArgument q11EdgeS005G013082F03AtanArgument q11EdgeS005G013082F03LogValue q11EdgeS005G013082F03AtanValue q11EdgeS005G013082F03
    q11EdgeS005G013082F03LogArgument_exact q11EdgeS005G013082F03AtanArgument_exact q11EdgeS005G013082F03LogValue_exact q11EdgeS005G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F03U = N3.frac (913515032114025707181) (213081574157867845000) := by simp only [q11EdgeS005G013082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (913515032114025707181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082F03LogValue.lo = N3.frac (3271489916061) (1099511627776) := by simp only [q11EdgeS005G013082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082F03LogValue.hi = N3.frac (102234059877) (34359738368) := by simp only [q11EdgeS005G013082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3271489916061 : Int) * (2199023255552 : Int) = (3271489916061 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) = N3.frac (3271489916061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (102234059877 : Int) * (68719476736 : Int) = (102234059877 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) = N3.frac (102234059877) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082F03AtanValue.lo = N3.frac (1450105591659) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082F03AtanValue.hi = N3.frac (1450105591661) (1099511627776) := by simp only [q11EdgeS005G013082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3271489916061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1072466660509 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1072466660509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (913515032114025707181 : Int) * (1072466660509 : Int) * (468571336902779461306878525440000 : Int) = (979714415816101040680584170415129 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (979714415816101040680584170415129) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (1450105591659 : Int) * (2928570855642371633167990784 : Int) = (4262232736069242444531796875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.lo) = N3.frac (4262232736069242444531796875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((979714415816101040680584170415129 : Int) * 2928570855642371633167990784 + (4262232736069242444531796875 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (1661671653587179831805671670415129 : Int) * 468571336902779461306878525440000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.lo)) = N3.frac (1661671653587179831805671670415129) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((102234059877 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (33514583141 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (33514583141) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14642854278211858165839953920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (913515032114025707181 : Int) * (33514583141 : Int) * (14642854278211858165839953920000 : Int) = (30616075494338799555528945235521 : Int) * 213081574157867845000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (30616075494338799555528945235521) (14642854278211858165839953920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (1450105591661 : Int) * (2928570855642371633167990784 : Int) = (4262232736075120958152578125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.hi) = N3.frac (4262232736075120958152578125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14642854278211858165839953920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14642854278211858165839953920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((30616075494338799555528945235521 : Int) * 2928570855642371633167990784 + (4262232736075120958152578125 : Int) * 14642854278211858165839953920000) * (14642854278211858165839953920000 : Int) = (51927239174714404346291835860521 : Int) * 14642854278211858165839953920000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.hi)) = N3.frac (51927239174714404346291835860521) (14642854278211858165839953920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt79 : (3899144400810 : Int) * 468571336902779461306878525440000 ≤ (1661671653587179831805671670415129 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1661671653587179831805671670415129 : Int) * 1099511627776 < ((3899144400810 : Int)+1) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.lo))) = N3.frac (3899144400810) 1099511627776 := root129_rdn_cert (3899144400810 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14642854278211858165839953920000 : Nat) := by decide +kernel
  have hInt83 : ((3899144400820 : Int)-1) * 14642854278211858165839953920000 < (51927239174714404346291835860521 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (51927239174714404346291835860521 : Int) * 1099511627776 ≤ (3899144400820 : Int) * 14642854278211858165839953920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.hi))) = N3.frac (3899144400820) 1099511627776 := root129_rup_cert (3899144400820 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082F03.g.lo = N3.frac (1949572200405) (549755813888) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3899144400810 : Int) * 549755813888 = (1949572200405 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.lo))) = q11EdgeS005G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082F03.g.hi = N3.frac (974786100205) (274877906944) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3899144400820 : Int) * 274877906944 = (974786100205 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F03AtanValue.hi))) = q11EdgeS005G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082F03.l.lo = N3.frac (3271489916061) (2199023255552) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3271489916061 : Int) * 2199023255552 = (3271489916061 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.lo) = q11EdgeS005G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082F03.l.hi = N3.frac (102234059877) (68719476736) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (102234059877 : Int) * 68719476736 = (102234059877 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F03LogValue.hi) = q11EdgeS005G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082F03.a.lo = N3.frac (1450105591659) (1099511627776) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1450105591659 : Int) * 1099511627776 = (1450105591659 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082F03AtanValue.lo = q11EdgeS005G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082F03.a.hi = N3.frac (1450105591661) (1099511627776) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1450105591661 : Int) * 1099511627776 = (1450105591661 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082F03AtanValue.hi = q11EdgeS005G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082F03_exact : edge (q11EdgeS005G013082X + frequencyEdge 3) q11EdgeS005G013082Y = q11EdgeS005G013082F03 := by
  rw [q11EdgeS005G013082F03U_exact]
  exact q11EdgeS005G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
