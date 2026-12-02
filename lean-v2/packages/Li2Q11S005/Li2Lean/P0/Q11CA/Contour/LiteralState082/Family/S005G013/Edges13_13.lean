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

def q11EdgeS005G013082F04U : Rat := ((1126596606271893552181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082F04LogArgument : Rat := ((1324510989086885033325699661589602169856761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082F04AtanArgument : Rat := ((1126596606271893552181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082F04U_exact : q11EdgeS005G013082X + frequencyEdge 4 = q11EdgeS005G013082F04U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 2 + (9 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (1126596606271893552181 : Int) * 213081574157867845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X + frequencyEdge 4) = N3.frac (1126596606271893552181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082F04U = N3.frac (1126596606271893552181) (213081574157867845000) := by simp only [q11EdgeS005G013082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1126596606271893552181 : Int) * 213081574157867845000 = (1126596606271893552181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X + frequencyEdge 4) = q11EdgeS005G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082F04LogArgument_exact : q11EdgeS005G013082F04U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082F04LogArgument := by
  have hBridge1 : q11EdgeS005G013082F04U = N3.frac (1126596606271893552181) (213081574157867845000) := by simp only [q11EdgeS005G013082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126596606271893552181 : Int) * (1126596606271893552181 : Int) * (45403757245594933818098316484944025000000 : Int) = (1269219913263347942234723099089602169856761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04U * q11EdgeS005G013082F04U) = N3.frac (1269219913263347942234723099089602169856761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04U ^ 2) = (q11EdgeS005G013082F04U * q11EdgeS005G013082F04U) := pow_two q11EdgeS005G013082F04U
  have hBridge8 : (q11EdgeS005G013082F04U ^ 2) = N3.frac (1269219913263347942234723099089602169856761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1269219913263347942234723099089602169856761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082F04U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082F04LogArgument = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 = (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082F04U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082F04AtanArgument_exact : q11EdgeS005G013082F04U / q11EdgeS005G013082Y = q11EdgeS005G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G013082F04U = N3.frac (1126596606271893552181) (213081574157867845000) := by simp only [q11EdgeS005G013082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1126596606271893552181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (1126596606271893552181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04U / q11EdgeS005G013082Y) = N3.frac (1126596606271893552181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082F04AtanArgument = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1126596606271893552181 : Int) * 235140544831250000000 = (1126596606271893552181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F04U / q11EdgeS005G013082Y) = q11EdgeS005G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082F04LogK : Int := 5
def q11EdgeS005G013082F04LogDown : Rat := ((501168337285 : Rat) / 549755813888)
def q11EdgeS005G013082F04LogUp : Rat := ((1002336674571 : Rat) / 1099511627776)
def q11EdgeS005G013082F04LogY : Rat := ((-48587476603 : Rat) / 1050924151173)
theorem q11EdgeS005G013082F04LogK_exact : logRed q11EdgeS005G013082F04LogArgument = q11EdgeS005G013082F04LogK := by
  have hBridge1 : q11EdgeS005G013082F04LogArgument = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-19188576345060179195011584431706323775159 : Int) * 1324510989086885033325699661589602169856761 + (559766014439932053096829064095945409207032 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082F04LogArgument.num = (1324510989086885033325699661589602169856761 : Int) ∧ q11EdgeS005G013082F04LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (-19188576345060179195011584431706323775159) (559766014439932053096829064095945409207032) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1324510989086885033325699661589602169856761 := by decide +kernel
  have hInt6 : (1324510989086885033325699661589602169856761 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1324510989086885033325699661589602169856761 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1324510989086885033325699661589602169856761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F04LogArgument / pow2z (4 : Int)) = N3.frac (1324510989086885033325699661589602169856761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (726460115929518941089573063759104400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 726460115929518941089573063759104400000000 < (1324510989086885033325699661589602169856761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1324510989086885033325699661589602169856761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082F04LogArgument (4) he hBridge42
theorem q11EdgeS005G013082F04LogDown_exact : rdn (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK) = q11EdgeS005G013082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogArgument = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1452920231859037882179146127518208800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1324510989086885033325699661589602169856761 : Int) * 1 * (1452920231859037882179146127518208800000000 : Int) = (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK) = N3.frac (1324510989086885033325699661589602169856761) (1452920231859037882179146127518208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1452920231859037882179146127518208800000000 : Nat) := by decide +kernel
  have hInt17 : (1002336674570 : Int) * 1452920231859037882179146127518208800000000 ≤ (1324510989086885033325699661589602169856761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1324510989086885033325699661589602169856761 : Int) * 1099511627776 < ((1002336674570 : Int)+1) * 1452920231859037882179146127518208800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK)) = N3.frac (1002336674570) 1099511627776 := root129_rdn_cert (1002336674570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F04LogDown = N3.frac (501168337285) (549755813888) := by simp only [q11EdgeS005G013082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1002336674570 : Int) * 549755813888 = (501168337285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK)) = q11EdgeS005G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F04LogUp_exact : rup (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK) = q11EdgeS005G013082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogArgument = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1452920231859037882179146127518208800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1324510989086885033325699661589602169856761 : Int) * 1 * (1452920231859037882179146127518208800000000 : Int) = (1324510989086885033325699661589602169856761 : Int) * 45403757245594933818098316484944025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK) = N3.frac (1324510989086885033325699661589602169856761) (1452920231859037882179146127518208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1452920231859037882179146127518208800000000 : Nat) := by decide +kernel
  have hInt17 : ((1002336674571 : Int)-1) * 1452920231859037882179146127518208800000000 < (1324510989086885033325699661589602169856761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1324510989086885033325699661589602169856761 : Int) * 1099511627776 ≤ (1002336674571 : Int) * 1452920231859037882179146127518208800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK)) = N3.frac (1002336674571) 1099511627776 := root129_rup_cert (1002336674571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F04LogUp = N3.frac (1002336674571) (1099511627776) := by simp only [q11EdgeS005G013082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1002336674571 : Int) * 1099511627776 = (1002336674571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082F04LogArgument / pow2z q11EdgeS005G013082F04LogK)) = q11EdgeS005G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F04LogY_exact : logCoordinate q11EdgeS005G013082F04LogDown = q11EdgeS005G013082F04LogY := by
  have hBridge1 : q11EdgeS005G013082F04LogDown = N3.frac (501168337285) (549755813888) := by simp only [q11EdgeS005G013082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((501168337285 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-48587476603 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082F04LogDown - (1 : Rat)) = N3.frac (-48587476603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((501168337285 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1050924151173 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F04LogDown + (1 : Rat)) = N3.frac (1050924151173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-48587476603 : Int) * 549755813888 * (1050924151173 : Int) = (-48587476603 : Int) * 549755813888 * (1050924151173 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082F04LogDown - (1 : Rat)) / (q11EdgeS005G013082F04LogDown + (1 : Rat))) = N3.frac (-48587476603) (1050924151173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082F04LogDown = ((q11EdgeS005G013082F04LogDown - (1 : Rat)) / (q11EdgeS005G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082F04LogDown = N3.frac (-48587476603) (1050924151173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-48587476603 : Int) * 1050924151173 = (-48587476603 : Int) * 1050924151173 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082F04LogDown = q11EdgeS005G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082F04LogH0 : Rat := ((70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812 : Rat) / 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985)
def q11EdgeS005G013082F04LogH1 : Rat := ((21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003 : Rat) / 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465)
def q11EdgeS005G013082F04LogH2 : Rat := ((11543569519347030910613435343101714065425396240110714999753655826872575072 : Rat) / 57629712874671463926317615790381328870587564743048584096963722692854131585)
def q11EdgeS005G013082F04LogH3 : Rat := ((1493338774189016801225713417954417656600044665039 : Rat) / 10435991248577551658286968629066905250115588511573)
def q11EdgeS005G013082F04LogH4 : Rat := ((150248197193202713355700 : Rat) / 1349873031856177347781691)
def q11EdgeS005G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F04LogP1 : Rat := ((2360742882647072419609 : Rat) / 1104441571518690557275929)
def q11EdgeS005G013082F04LogP2 : Rat := ((5573106957968809141879630662494645767712881 : Rat) / 1219791184898674869150424904696131782481042813041)
def q11EdgeS005G013082F04LogP3 : Rat := ((13156672585255743163741496982661550946251287325384367278666283529 : Rat) / 1347188093174138117758074135359563532039709305681655212656294816196590089)
def q11EdgeS005G013082F04LogP4 : Rat := ((31059521164960353787167730556868404941413673628261406964952675915430709427557653320161 : Rat) / 1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681)
def q11EdgeS005G013082F04LogP5 : Rat := ((73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049 : Rat) / 1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649)
def q11EdgeS005G013082F04LogP6 : Rat := ((173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841 : Rat) / 1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921)
theorem q11EdgeS005G013082F04LogH6_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 6 0 = q11EdgeS005G013082F04LogH6 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082F04LogH5_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 5 1 = q11EdgeS005G013082F04LogH5 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1104441571518690557275929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH6)) = q11EdgeS005G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 5 0 q11EdgeS005G013082F04LogH6 q11EdgeS005G013082F04LogH5 q11EdgeS005G013082F04LogH6_exact hBridge32
theorem q11EdgeS005G013082F04LogH4_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 4 2 = q11EdgeS005G013082F04LogH4 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH4 = N3.frac (150248197193202713355700) (1349873031856177347781691) := by simp only [q11EdgeS005G013082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12148857286705596130035219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (1 : Int) * (12148857286705596130035219 : Int) = (2360742882647072419609 : Int) * 1104441571518690557275929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH5) = N3.frac (2360742882647072419609) (12148857286705596130035219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12148857286705596130035219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1349873031856177347781691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12148857286705596130035219 + (2360742882647072419609 : Int) * 9) * (1349873031856177347781691 : Int) = (150248197193202713355700 : Int) * 9 * 12148857286705596130035219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH5)) = N3.frac (150248197193202713355700) (1349873031856177347781691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1349873031856177347781691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1349873031856177347781691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150248197193202713355700 : Int) * 1349873031856177347781691 = (150248197193202713355700 : Int) * 1349873031856177347781691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH5)) = q11EdgeS005G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 4 1 q11EdgeS005G013082F04LogH5 q11EdgeS005G013082F04LogH4 q11EdgeS005G013082F04LogH5_exact hBridge32
theorem q11EdgeS005G013082F04LogH3_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 3 3 = q11EdgeS005G013082F04LogH3 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH3 = N3.frac (1493338774189016801225713417954417656600044665039) (10435991248577551658286968629066905250115588511573) := by simp only [q11EdgeS005G013082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH4 = N3.frac (150248197193202713355700) (1349873031856177347781691) := by simp only [q11EdgeS005G013082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1349873031856177347781691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1490855892653935951183852661295272178587941215939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (150248197193202713355700 : Int) * (1490855892653935951183852661295272178587941215939 : Int) = (354697362154407148837250951306496858871921300 : Int) * 1104441571518690557275929 * 1349873031856177347781691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH4) = N3.frac (354697362154407148837250951306496858871921300) (1490855892653935951183852661295272178587941215939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1490855892653935951183852661295272178587941215939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10435991248577551658286968629066905250115588511573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1490855892653935951183852661295272178587941215939 + (354697362154407148837250951306496858871921300 : Int) * 7) * (10435991248577551658286968629066905250115588511573 : Int) = (1493338774189016801225713417954417656600044665039 : Int) * 7 * 1490855892653935951183852661295272178587941215939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH4)) = N3.frac (1493338774189016801225713417954417656600044665039) (10435991248577551658286968629066905250115588511573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10435991248577551658286968629066905250115588511573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10435991248577551658286968629066905250115588511573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1493338774189016801225713417954417656600044665039 : Int) * 10435991248577551658286968629066905250115588511573 = (1493338774189016801225713417954417656600044665039 : Int) * 10435991248577551658286968629066905250115588511573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH4)) = q11EdgeS005G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 3 2 q11EdgeS005G013082F04LogH4 q11EdgeS005G013082F04LogH3 q11EdgeS005G013082F04LogH4_exact hBridge32
theorem q11EdgeS005G013082F04LogH2_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 2 4 = q11EdgeS005G013082F04LogH2 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH2 = N3.frac (11543569519347030910613435343101714065425396240110714999753655826872575072) (57629712874671463926317615790381328870587564743048584096963722692854131585) := by simp only [q11EdgeS005G013082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH3 = N3.frac (1493338774189016801225713417954417656600044665039) (10435991248577551658286968629066905250115588511573) := by simp only [q11EdgeS005G013082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10435991248577551658286968629066905250115588511573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11525942574934292785263523158076265774117512948609716819392744538570826317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (1493338774189016801225713417954417656600044665039 : Int) * (11525942574934292785263523158076265774117512948609716819392744538570826317 : Int) = (3525388882547625069982437005089658261576658300199636072182257660349751 : Int) * 1104441571518690557275929 * 10435991248577551658286968629066905250115588511573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH3) = N3.frac (3525388882547625069982437005089658261576658300199636072182257660349751) (11525942574934292785263523158076265774117512948609716819392744538570826317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11525942574934292785263523158076265774117512948609716819392744538570826317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57629712874671463926317615790381328870587564743048584096963722692854131585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11525942574934292785263523158076265774117512948609716819392744538570826317 + (3525388882547625069982437005089658261576658300199636072182257660349751 : Int) * 5) * (57629712874671463926317615790381328870587564743048584096963722692854131585 : Int) = (11543569519347030910613435343101714065425396240110714999753655826872575072 : Int) * 5 * 11525942574934292785263523158076265774117512948609716819392744538570826317 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH3)) = N3.frac (11543569519347030910613435343101714065425396240110714999753655826872575072) (57629712874671463926317615790381328870587564743048584096963722692854131585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57629712874671463926317615790381328870587564743048584096963722692854131585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57629712874671463926317615790381328870587564743048584096963722692854131585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11543569519347030910613435343101714065425396240110714999753655826872575072 : Int) * 57629712874671463926317615790381328870587564743048584096963722692854131585 = (11543569519347030910613435343101714065425396240110714999753655826872575072 : Int) * 57629712874671463926317615790381328870587564743048584096963722692854131585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH3)) = q11EdgeS005G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 2 3 q11EdgeS005G013082F04LogH3 q11EdgeS005G013082F04LogH2 q11EdgeS005G013082F04LogH3_exact hBridge32
theorem q11EdgeS005G013082F04LogH1_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 1 5 = q11EdgeS005G013082F04LogH1 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH1 = N3.frac (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003) (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465) := by simp only [q11EdgeS005G013082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH2 = N3.frac (11543569519347030910613435343101714065425396240110714999753655826872575072) (57629712874671463926317615790381328870587564743048584096963722692854131585) := by simp only [q11EdgeS005G013082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57629712874671463926317615790381328870587564743048584096963722692854131585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (11543569519347030910613435343101714065425396240110714999753655826872575072 : Int) * (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) = (27251399583140189969873230168875349487876789683181012602565086239704863837072496259163537386848 : Int) * 1104441571518690557275929 * 57629712874671463926317615790381328870587564743048584096963722692854131585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH2) = N3.frac (27251399583140189969873230168875349487876789683181012602565086239704863837072496259163537386848) (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 + (27251399583140189969873230168875349487876789683181012602565086239704863837072496259163537386848 : Int) * 3) * (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) = (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003 : Int) * 3 * 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH2)) = N3.frac (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003) (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003 : Int) * 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 = (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003 : Int) * 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH2)) = q11EdgeS005G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 1 4 q11EdgeS005G013082F04LogH2 q11EdgeS005G013082F04LogH1 q11EdgeS005G013082F04LogH2_exact hBridge32
theorem q11EdgeS005G013082F04LogH0_exact : hsum (q11EdgeS005G013082F04LogY ^ 2) 0 6 = q11EdgeS005G013082F04LogH0 := by
  have hBridge1 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge8 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F04LogH0 = N3.frac (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812) (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985) := by simp only [q11EdgeS005G013082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F04LogH1 = N3.frac (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003) (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465) := by simp only [q11EdgeS005G013082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2360742882647072419609 : Int) * (21243468284074162061392265792917367019437598729545235718320571198307796748910163331422993710426003 : Int) * (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) = (50150366554366894470009157885946044835220750456211141863353105523051284795300391950761322553654220491224388451360692827 : Int) * 1104441571518690557275929 * 63648650653473065614267177688245475009849165819586164117154018336204275655219272505491490519117465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH1) = N3.frac (50150366554366894470009157885946044835220750456211141863353105523051284795300391950761322553654220491224388451360692827) (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 + (50150366554366894470009157885946044835220750456211141863353105523051284795300391950761322553654220491224388451360692827 : Int) * 1) * (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) = (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812 : Int) * 1 * 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH1)) = N3.frac (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812) (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812 : Int) * 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 = (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812 : Int) * 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F04LogY ^ 2) * q11EdgeS005G013082F04LogH1)) = q11EdgeS005G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 0 5 q11EdgeS005G013082F04LogH1 q11EdgeS005G013082F04LogH0 q11EdgeS005G013082F04LogH1_exact hBridge32
theorem q11EdgeS005G013082F04LogP0_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F04LogP0 := by
  have hBridge1 : q11EdgeS005G013082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F04LogP1_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F04LogP1 := by
  have hBridge1 : q11EdgeS005G013082F04LogP1 = N3.frac (2360742882647072419609) (1104441571518690557275929) := by simp only [q11EdgeS005G013082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2360742882647072419609 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP0 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2360742882647072419609 : Int) * 1104441571518690557275929 = (2360742882647072419609 : Int) * 1104441571518690557275929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP0 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 0 q11EdgeS005G013082F04LogP0 q11EdgeS005G013082F04LogP1 q11EdgeS005G013082F04LogP0_exact hBridge19
theorem q11EdgeS005G013082F04LogP2_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F04LogP2 := by
  have hBridge1 : q11EdgeS005G013082F04LogP2 = N3.frac (5573106957968809141879630662494645767712881) (1219791184898674869150424904696131782481042813041) := by simp only [q11EdgeS005G013082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP1 = N3.frac (2360742882647072419609) (1104441571518690557275929) := by simp only [q11EdgeS005G013082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1219791184898674869150424904696131782481042813041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2360742882647072419609 : Int) * (2360742882647072419609 : Int) * (1219791184898674869150424904696131782481042813041 : Int) = (5573106957968809141879630662494645767712881 : Int) * 1104441571518690557275929 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP1 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (5573106957968809141879630662494645767712881) (1219791184898674869150424904696131782481042813041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1219791184898674869150424904696131782481042813041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1219791184898674869150424904696131782481042813041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5573106957968809141879630662494645767712881 : Int) * 1219791184898674869150424904696131782481042813041 = (5573106957968809141879630662494645767712881 : Int) * 1219791184898674869150424904696131782481042813041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP1 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 1 q11EdgeS005G013082F04LogP1 q11EdgeS005G013082F04LogP2 q11EdgeS005G013082F04LogP1_exact hBridge19
theorem q11EdgeS005G013082F04LogP3_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F04LogP3 := by
  have hBridge1 : q11EdgeS005G013082F04LogP3 = N3.frac (13156672585255743163741496982661550946251287325384367278666283529) (1347188093174138117758074135359563532039709305681655212656294816196590089) := by simp only [q11EdgeS005G013082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP2 = N3.frac (5573106957968809141879630662494645767712881) (1219791184898674869150424904696131782481042813041) := by simp only [q11EdgeS005G013082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1219791184898674869150424904696131782481042813041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1347188093174138117758074135359563532039709305681655212656294816196590089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5573106957968809141879630662494645767712881 : Int) * (2360742882647072419609 : Int) * (1347188093174138117758074135359563532039709305681655212656294816196590089 : Int) = (13156672585255743163741496982661550946251287325384367278666283529 : Int) * 1219791184898674869150424904696131782481042813041 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP2 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (13156672585255743163741496982661550946251287325384367278666283529) (1347188093174138117758074135359563532039709305681655212656294816196590089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1347188093174138117758074135359563532039709305681655212656294816196590089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1347188093174138117758074135359563532039709305681655212656294816196590089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13156672585255743163741496982661550946251287325384367278666283529 : Int) * 1347188093174138117758074135359563532039709305681655212656294816196590089 = (13156672585255743163741496982661550946251287325384367278666283529 : Int) * 1347188093174138117758074135359563532039709305681655212656294816196590089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP2 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 2 q11EdgeS005G013082F04LogP2 q11EdgeS005G013082F04LogP3 q11EdgeS005G013082F04LogP2_exact hBridge19
theorem q11EdgeS005G013082F04LogP4_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F04LogP4 := by
  have hBridge1 : q11EdgeS005G013082F04LogP4 = N3.frac (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161) (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681) := by simp only [q11EdgeS005G013082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP3 = N3.frac (13156672585255743163741496982661550946251287325384367278666283529) (1347188093174138117758074135359563532039709305681655212656294816196590089) := by simp only [q11EdgeS005G013082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1347188093174138117758074135359563532039709305681655212656294816196590089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13156672585255743163741496982661550946251287325384367278666283529 : Int) * (2360742882647072419609 : Int) * (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 : Int) = (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161 : Int) * 1347188093174138117758074135359563532039709305681655212656294816196590089 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP3 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161) (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161 : Int) * 1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 = (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161 : Int) * 1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP3 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 3 q11EdgeS005G013082F04LogP3 q11EdgeS005G013082F04LogP4 q11EdgeS005G013082F04LogP3_exact hBridge19
theorem q11EdgeS005G013082F04LogP5_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F04LogP5 := by
  have hBridge1 : q11EdgeS005G013082F04LogP5 = N3.frac (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049) (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649) := by simp only [q11EdgeS005G013082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP4 = N3.frac (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161) (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681) := by simp only [q11EdgeS005G013082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31059521164960353787167730556868404941413673628261406964952675915430709427557653320161 : Int) * (2360742882647072419609 : Int) * (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 : Int) = (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049 : Int) * 1487890534756513222151700257647296818412058421756559680660743285781398651680450526102398479667681 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP4 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049) (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049 : Int) * 1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 = (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049 : Int) * 1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP4 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 4 q11EdgeS005G013082F04LogP4 q11EdgeS005G013082F04LogP5 q11EdgeS005G013082F04LogP4_exact hBridge19
theorem q11EdgeS005G013082F04LogP6_exact : (q11EdgeS005G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F04LogP6 := by
  have hBridge1 : q11EdgeS005G013082F04LogP6 = N3.frac (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841) (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921) := by simp only [q11EdgeS005G013082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F04LogP5 = N3.frac (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049) (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649) := by simp only [q11EdgeS005G013082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge10 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge9.trans hBridge8
  have hInt11 : (1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73323543528606262527365805405840273202694160794634188211453795742972454312093992928866885881224570611437049 : Int) * (2360742882647072419609 : Int) * (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 : Int) = (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841 : Int) * 1643288160454268336193931682817645344041531925347434755369281359998638708500240650017866901706716301238542342884540550649 * 1104441571518690557275929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F04LogP5 * (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841) (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841 : Int) * 1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 = (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841 : Int) * 1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F04LogP5 * (q11EdgeS005G013082F04LogY ^ 2)) = q11EdgeS005G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04LogY ^ 2) 5 q11EdgeS005G013082F04LogP5 q11EdgeS005G013082F04LogP6 q11EdgeS005G013082F04LogP5_exact hBridge19
def q11EdgeS005G013082F04LogPositive : QI := ⟨((1854438370309 : Rat) / 549755813888), ((3708876740621 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082F04LogPositive_exact : logPos q11EdgeS005G013082F04LogArgument q11EdgeS005G013082F04LogK = q11EdgeS005G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082F04LogArgument q11EdgeS005G013082F04LogK q11EdgeS005G013082F04LogDown q11EdgeS005G013082F04LogUp q11EdgeS005G013082F04LogY q11EdgeS005G013082F04LogH0 q11EdgeS005G013082F04LogP6 q11EdgeS005G013082F04LogPositive
    q11EdgeS005G013082F04LogDown_exact q11EdgeS005G013082F04LogUp_exact q11EdgeS005G013082F04LogY_exact q11EdgeS005G013082F04LogH0_exact q11EdgeS005G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04LogDown = N3.frac (501168337285) (549755813888) := by simp only [q11EdgeS005G013082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F04LogUp = N3.frac (1002336674571) (1099511627776) := by simp only [q11EdgeS005G013082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F04LogY = N3.frac (-48587476603) (1050924151173) := by simp only [q11EdgeS005G013082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082F04LogH0 = N3.frac (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812) (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985) := by simp only [q11EdgeS005G013082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F04LogP6 = N3.frac (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841) (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921) := by simp only [q11EdgeS005G013082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (501168337285 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1050924151173 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-48587476603 : Int) * 1 < (0 : Int) * 1050924151173 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082F04LogY) = N3.frac (48587476603) (1050924151173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-48587476603) (1050924151173))
  have hInt18 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-48587476603 : Int) * (70346366119320290164988197811751885762167419779207586788215944616575929370638928198270623228896518217917757945178928692812 : Int) * (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) = (-3417952417928546504654535070949630547910438331091128048952534125169426774268899438994470851196237892421242319539598554510608424277636 : Int) * 1050924151173 * 70296215752765923270518188653865939717332199028751375646352591511052878085843627806319861906342863997426533556727567999985 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0) = N3.frac (-3417952417928546504654535070949630547910438331091128048952534125169426774268899438994470851196237892421242319539598554510608424277636) (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3417952417928546504654535070949630547910438331091128048952534125169426774268899438994470851196237892421242319539598554510608424277636 : Int) * (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) = (-6835904835857093009309070141899261095820876662182256097905068250338853548537798877988941702392475784842484639079197109021216848555272 : Int) * 1 * 73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) = N3.frac (-6835904835857093009309070141899261095820876662182256097905068250338853548537798877988941702392475784842484639079197109021216848555272) (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1907338802836691219347228078400799976969509915959440533337187358665435342779405492817573174794426885144238351921174234043767095701095434798493699515313901333 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48587476603 : Int) * (173098033515620040367463243323087405473201701119941037937037509482123034778258550191344698805523234984297264307279861865016693841 : Int) * (1907338802836691219347228078400799976969509915959440533337187358665435342779405492817573174794426885144238351921174234043767095701095434798493699515313901333 : Int) = (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 1050924151173 * 1814915758390170246592542743591673422612352177114924449667829004790756706999118704720608936579440678508105876176854477355303704614004911093027921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) = N3.frac (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123) (1907338802836691219347228078400799976969509915959440533337187358665435342779405492817573174794426885144238351921174234043767095701095434798493699515313901333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1050924151173 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-48587476603 : Int) * (-48587476603 : Int) * (1104441571518690557275929 : Int) = (2360742882647072419609 : Int) * 1050924151173 * 1050924151173 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) = N3.frac (2360742882647072419609) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082F04LogY ^ 2) = (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogY) := pow_two q11EdgeS005G013082F04LogY
  have hBridge39 : (q11EdgeS005G013082F04LogY ^ 2) = N3.frac (2360742882647072419609) (1104441571518690557275929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1104441571518690557275929 - (2360742882647072419609 : Int) * 1) * (1104441571518690557275929 : Int) = (1102080828636043484856320 : Int) * 1 * 1104441571518690557275929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2)) = N3.frac (1102080828636043484856320) (1104441571518690557275929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1907338802836691219347228078400799976969509915959440533337187358665435342779405492817573174794426885144238351921174234043767095701095434798493699515313901333 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1104441571518690557275929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1903261867831970504385028225928384680378039290085745148016017414396638804971610690872014211790970341833101136994284362662524355725538692547036755245284720640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1102080828636043484856320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 1104441571518690557275929 * (1903261867831970504385028225928384680378039290085745148016017414396638804971610690872014211790970341833101136994284362662524355725538692547036755245284720640 : Int) = (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 1907338802836691219347228078400799976969509915959440533337187358665435342779405492817573174794426885144238351921174234043767095701095434798493699515313901333 * (1102080828636043484856320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))) = N3.frac (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123) (1903261867831970504385028225928384680378039290085745148016017414396638804971610690872014211790970341833101136994284362662524355725538692547036755245284720640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1903261867831970504385028225928384680378039290085745148016017414396638804971610690872014211790970341833101136994284362662524355725538692547036755245284720640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) = (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 1 * 1903261867831970504385028225928384680378039290085745148016017414396638804971610690872014211790970341833101136994284362662524355725538692547036755245284720640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2)))) = N3.frac (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123) (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G013082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G013082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1002336674571 : Int) * 549755813888 - (501168337285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1002336674570 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (501168337285 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1002336674570 : Int) = (1 : Int) * 1099511627776 * (501168337285 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) / q11EdgeS005G013082F04LogDown) = N3.frac (1) (1002336674570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6835904835857093009309070141899261095820876662182256097905068250338853548537798877988941702392475784842484639079197109021216848555272 : Int) * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 - (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405) * (135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760 : Int) = (-12579494804045770586615775338150426492721976284696110066237146643828215760641523528031260085648154730436132668378444861284128689318338202827656420761372413 : Int) * 73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) = N3.frac (-12579494804045770586615775338150426492721976284696110066237146643828215760641523528031260085648154730436132668378444861284128689318338202827656420761372413) (135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12579494804045770586615775338150426492721976284696110066237146643828215760641523528031260085648154730436132668378444861284128689318338202827656420761372413 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760) * (2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000 : Int) = (8746678571044768379755605024055301899565054186359616403439158319637011935310581006812494344603771100911720616990009795685833190740411581781819513891380837267442742954167 : Int) * 135947276273712178884644873280598905741288520720410367715429815314045628926543620776572443699355024416650081213877454475894596837538478039074053946091765760 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogK : Rat) * L2.lo)) = N3.frac (8746678571044768379755605024055301899565054186359616403439158319637011935310581006812494344603771100911720616990009795685833190740411581781819513891380837267442742954167) (2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6835904835857093009309070141899261095820876662182256097905068250338853548537798877988941702392475784842484639079197109021216848555272 : Int) * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 + (8410396653465498546392035857423005283153161796664934077505345379096043599055992600506661726321442226972414401926867290939570556204001702123 : Int) * 73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405) * (190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064 : Int) = (-17611292725664075457103424087211178532996423829372440831467286635385871062759981300826324497510376419945895207152932016832019394298757108130496507465240529 : Int) * 73875990870649599140028975466921542202373328820352034473199161467222051349883867579967640918853951971201261434531720043992873401732405 * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) = N3.frac (-17611292725664075457103424087211178532996423829372440831467286635385871062759981300826324497510376419945895207152932016832019394298757108130496507465240529) (190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1002336674570 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-17611292725664075457103424087211178532996423829372440831467286635385871062759981300826324497510376419945895207152932016832019394298757108130496507465240529 : Int) * 1002336674570 + (1 : Int) * 190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064) * (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) = (-88056463627370964819566762376423715603710736977257650898848879107177635456605656936161526352275630291359525441553758518568046920510822456132559655508987669 : Int) * 190326186783197050438502822592838468037803929008574514801601741439663880497161069087201421179097034183310113699428436266252435572553869254703675524528472064 * 1002336674570 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) / q11EdgeS005G013082F04LogDown)) = N3.frac (-88056463627370964819566762376423715603710736977257650898848879107177635456605656936161526352275630291359525441553758518568046920510822456132559655508987669) (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-88056463627370964819566762376423715603710736977257650898848879107177635456605656936161526352275630291359525441553758518568046920510822456132559655508987669 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320) * (18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000 : Int) = (61226749997331487584900216530924672731966397439214963468821961433123188728637786440388588251499668876976706770990248878428983403816976376395720647592419804379629258359551 : Int) * 951630933915985252192514112964192340189019645042872574008008707198319402485805345436007105895485170916550568497142181331262177862769346273518377622642360320 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) / q11EdgeS005G013082F04LogDown)) + ((q11EdgeS005G013082F04LogK : Rat) * L2.hi)) = N3.frac (61226749997331487584900216530924672731966397439214963468821961433123188728637786440388588251499668876976706770990248878428983403816976376395720647592419804379629258359551) (18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3708876740618 : Int) * 2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000 ≤ (8746678571044768379755605024055301899565054186359616403439158319637011935310581006812494344603771100911720616990009795685833190740411581781819513891380837267442742954167 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (8746678571044768379755605024055301899565054186359616403439158319637011935310581006812494344603771100911720616990009795685833190740411581781819513891380837267442742954167 : Int) * 1099511627776 < ((3708876740618 : Int)+1) * 2592988515352481439297578302013376345468302168281752924259754473000443056612846770793389200198269356091500877645062531965152680159349022656899527475200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogK : Rat) * L2.lo))) = N3.frac (3708876740618) 1099511627776 := root129_rdn_cert (3708876740618 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3708876740621 : Int)-1) * 18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000 < (61226749997331487584900216530924672731966397439214963468821961433123188728637786440388588251499668876976706770990248878428983403816976376395720647592419804379629258359551 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (61226749997331487584900216530924672731966397439214963468821961433123188728637786440388588251499668876976706770990248878428983403816976376395720647592419804379629258359551 : Int) * 1099511627776 ≤ (3708876740621 : Int) * 18150919607467370075083048114093634418278115177972270469818281311003101396289927395553724401387885492640506143515437723756068761115443158598296692326400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) / q11EdgeS005G013082F04LogDown)) + ((q11EdgeS005G013082F04LogK : Rat) * L2.hi))) = N3.frac (3708876740621) 1099511627776 := root129_rup_cert (3708876740621 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082F04LogPositive.lo = N3.frac (1854438370309) (549755813888) := by simp only [q11EdgeS005G013082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082F04LogPositive.hi = N3.frac (3708876740621) (1099511627776) := by simp only [q11EdgeS005G013082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3708876740618 : Int) * 549755813888 = (1854438370309 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogK : Rat) * L2.lo))) = q11EdgeS005G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3708876740621 : Int) * 1099511627776 = (3708876740621 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082F04LogY * q11EdgeS005G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F04LogY) * q11EdgeS005G013082F04LogP6) / ((1 : Rat) - (q11EdgeS005G013082F04LogY ^ 2))))) + ((q11EdgeS005G013082F04LogUp - q11EdgeS005G013082F04LogDown) / q11EdgeS005G013082F04LogDown)) + ((q11EdgeS005G013082F04LogK : Rat) * L2.hi))) = q11EdgeS005G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082F04LogValue : QI := ⟨((1854438370309 : Rat) / 549755813888), ((3708876740621 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082F04LogValue_exact : logI q11EdgeS005G013082F04LogArgument = q11EdgeS005G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082F04LogArgument q11EdgeS005G013082F04LogK q11EdgeS005G013082F04LogPositive q11EdgeS005G013082F04LogValue q11EdgeS005G013082F04LogK_exact q11EdgeS005G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04LogArgument = N3.frac (1324510989086885033325699661589602169856761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (1324510989086885033325699661589602169856761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F04LogPositive.lo = N3.frac (1854438370309) (549755813888) := by simp only [q11EdgeS005G013082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082F04LogPositive.hi = N3.frac (3708876740621) (1099511627776) := by simp only [q11EdgeS005G013082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082F04LogValue.lo = N3.frac (1854438370309) (549755813888) := by simp only [q11EdgeS005G013082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082F04LogValue.hi = N3.frac (3708876740621) (1099511627776) := by simp only [q11EdgeS005G013082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1854438370309 : Int) * 549755813888 = (1854438370309 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F04LogPositive.lo = q11EdgeS005G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3708876740621 : Int) * 1099511627776 = (3708876740621 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082F04LogPositive.hi = q11EdgeS005G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082F04AtanMagnitude : Rat := ((1126596606271893552181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082F04AtanReduced : Rat := ((235140544831250000000 : Rat) / 1126596606271893552181)
def q11EdgeS005G013082F04AtanRatio : Rat := ((-186034426946893552181 : Rat) / 4741526969918824208724)
def q11EdgeS005G013082F04AtanDown : Rat := ((-21569740813 : Rat) / 549755813888)
def q11EdgeS005G013082F04AtanUp : Rat := ((-43139481625 : Rat) / 1099511627776)
def q11EdgeS005G013082F04AtanIndex : Nat := 1
theorem q11EdgeS005G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082F04AtanArgument = q11EdgeS005G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082F04AtanArgument = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (1126596606271893552181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082F04AtanMagnitude = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1126596606271893552181 : Int) * 235140544831250000000 = (1126596606271893552181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F04AtanArgument = q11EdgeS005G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082F04AtanMagnitude = q11EdgeS005G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G013082F04AtanMagnitude = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (1126596606271893552181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (1126596606271893552181 : Int) = (235140544831250000000 : Int) * 1 * (1126596606271893552181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082F04AtanMagnitude) = N3.frac (235140544831250000000) (1126596606271893552181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082F04AtanReduced = N3.frac (235140544831250000000) (1126596606271893552181) := by simp only [q11EdgeS005G013082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 1126596606271893552181 = (235140544831250000000 : Int) * 1126596606271893552181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082F04AtanMagnitude) = q11EdgeS005G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082F04AtanIndex_exact : atIdx q11EdgeS005G013082F04AtanReduced = q11EdgeS005G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G013082F04AtanReduced = N3.frac (235140544831250000000) (1126596606271893552181) := by simp only [q11EdgeS005G013082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1126596606271893552181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1126596606271893552181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1126596606271893552181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (235140544831250000000 : Int) * 8 < (3 : Int) * 1126596606271893552181 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082F04AtanIndex]
theorem q11EdgeS005G013082F04AtanRatio_exact : (q11EdgeS005G013082F04AtanReduced - (q11EdgeS005G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082F04AtanReduced * ((q11EdgeS005G013082F04AtanIndex : Rat) / 4)) = q11EdgeS005G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G013082F04AtanReduced = N3.frac (235140544831250000000) (1126596606271893552181) := by simp only [q11EdgeS005G013082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4506386425087574208724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 4 - (1 : Int) * 1126596606271893552181) * (4506386425087574208724 : Int) = (-186034426946893552181 : Int) * 1126596606271893552181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082F04AtanReduced - ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-186034426946893552181) (4506386425087574208724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (1 : Int) * (1126596606271893552181 : Int) = (58785136207812500000 : Int) * 1126596606271893552181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F04AtanReduced * ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (58785136207812500000) (1126596606271893552181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1126596606271893552181 + (58785136207812500000 : Int) * 1) * (1126596606271893552181 : Int) = (1185381742479706052181 : Int) * 1 * 1126596606271893552181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082F04AtanReduced * ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1185381742479706052181) (1126596606271893552181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4506386425087574208724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1126596606271893552181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4741526969918824208724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1185381742479706052181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-186034426946893552181 : Int) * 1126596606271893552181 * (4741526969918824208724 : Int) = (-186034426946893552181 : Int) * 4506386425087574208724 * (1185381742479706052181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082F04AtanReduced - ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F04AtanReduced * ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-186034426946893552181) (4741526969918824208724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082F04AtanRatio = N3.frac (-186034426946893552181) (4741526969918824208724) := by simp only [q11EdgeS005G013082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4741526969918824208724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4741526969918824208724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-186034426946893552181 : Int) * 4741526969918824208724 = (-186034426946893552181 : Int) * 4741526969918824208724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082F04AtanReduced - ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F04AtanReduced * ((q11EdgeS005G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082F04AtanDown_exact : rdn q11EdgeS005G013082F04AtanRatio = q11EdgeS005G013082F04AtanDown := by
  have hBridge1 : q11EdgeS005G013082F04AtanRatio = N3.frac (-186034426946893552181) (4741526969918824208724) := by simp only [q11EdgeS005G013082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4741526969918824208724 : Nat) := by decide +kernel
  have hInt3 : (-43139481626 : Int) * 4741526969918824208724 ≤ (-186034426946893552181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-186034426946893552181 : Int) * 1099511627776 < ((-43139481626 : Int)+1) * 4741526969918824208724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082F04AtanRatio) = N3.frac (-43139481626) 1099511627776 := root129_rdn_cert (-43139481626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43139481626 : Int) * 549755813888 = (-21569740813 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082F04AtanRatio) = q11EdgeS005G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082F04AtanUp_exact : rup q11EdgeS005G013082F04AtanRatio = q11EdgeS005G013082F04AtanUp := by
  have hBridge1 : q11EdgeS005G013082F04AtanRatio = N3.frac (-186034426946893552181) (4741526969918824208724) := by simp only [q11EdgeS005G013082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4741526969918824208724 : Nat) := by decide +kernel
  have hInt3 : ((-43139481625 : Int)-1) * 4741526969918824208724 < (-186034426946893552181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-186034426946893552181 : Int) * 1099511627776 ≤ (-43139481625 : Int) * 4741526969918824208724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082F04AtanRatio) = N3.frac (-43139481625) 1099511627776 := root129_rup_cert (-43139481625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F04AtanUp = N3.frac (-43139481625) (1099511627776) := by simp only [q11EdgeS005G013082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43139481625 : Int) * 1099511627776 = (-43139481625 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082F04AtanRatio) = q11EdgeS005G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082F04AtanH0 : Rat := ((8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G013082F04AtanH1 : Rat := ((9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G013082F04AtanH2 : Rat := ((19110629485635892649151425431474971067465409027682982678941112720439417437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G013082F04AtanH3 : Rat := ((9032227716289210551597404952848826047978821186735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G013082F04AtanH4 : Rat := ((3320358720471570249333263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F04AtanP1 : Rat := ((465253718739997900969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G013082F04AtanP2 : Rat := ((216461022801397074023642998922525931138961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G013082F04AtanP3 : Rat := ((100709295820613466798457808091569317695095097601301375455553209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G013082F04AtanP4 : Rat := ((46855374392226943984172101673486060066436103362112227941015278913963012814692159521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G013082F04AtanP5 : Rat := ((21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G013082F04AtanP6 : Rat := ((10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G013082F04AtanH6_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 6 0 = q11EdgeS005G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082F04AtanH5_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 5 1 = q11EdgeS005G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-465253718739997900969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH6)) = q11EdgeS005G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 5 0 q11EdgeS005G013082F04AtanH6 q11EdgeS005G013082F04AtanH5 q11EdgeS005G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ca74a4c3418ccb9 : q11EdgeS005G013082F04AtanH4 = N3.frac (3320358720471570249333263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanH4_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 4 2 = q11EdgeS005G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH4 = N3.frac (3320358720471570249333263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ca74a4c3418ccb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465253718739997900969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-465253718739997900969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH5) = N3.frac (-465253718739997900969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-465253718739997900969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320358720471570249333263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH5)) = N3.frac (3320358720471570249333263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320358720471570249333263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320358720471570249333263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH5)) = q11EdgeS005G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 4 1 q11EdgeS005G013082F04AtanH5 q11EdgeS005G013082F04AtanH4 q11EdgeS005G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fc4360ad29488280 : q11EdgeS005G013082F04AtanH3 = N3.frac (9032227716289210551597404952848826047978821186735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanH3_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 3 3 = q11EdgeS005G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH3 = N3.frac (9032227716289210551597404952848826047978821186735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc4360ad29488280
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH4 = N3.frac (3320358720471570249333263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ca74a4c3418ccb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-465253718739997900969 : Int) * (3320358720471570249333263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1544809242250179255413564226167876591751631847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH4) = N3.frac (-1544809242250179255413564226167876591751631847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1544809242250179255413564226167876591751631847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032227716289210551597404952848826047978821186735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH4)) = N3.frac (9032227716289210551597404952848826047978821186735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032227716289210551597404952848826047978821186735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032227716289210551597404952848826047978821186735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH4)) = q11EdgeS005G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 3 2 q11EdgeS005G013082F04AtanH4 q11EdgeS005G013082F04AtanH3 q11EdgeS005G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f47047f926f78c2a : q11EdgeS005G013082F04AtanH2 = N3.frac (19110629485635892649151425431474971067465409027682982678941112720439417437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanH2_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 2 4 = q11EdgeS005G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH2 = N3.frac (19110629485635892649151425431474971067465409027682982678941112720439417437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f47047f926f78c2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH3 = N3.frac (9032227716289210551597404952848826047978821186735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc4360ad29488280
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-465253718739997900969 : Int) * (9032227716289210551597404952848826047978821186735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4202277533510033923543563751388697345813008634665770393880885586446215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH3) = N3.frac (-4202277533510033923543563751388697345813008634665770393880885586446215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4202277533510033923543563751388697345813008634665770393880885586446215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110629485635892649151425431474971067465409027682982678941112720439417437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH3)) = N3.frac (19110629485635892649151425431474971067465409027682982678941112720439417437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110629485635892649151425431474971067465409027682982678941112720439417437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110629485635892649151425431474971067465409027682982678941112720439417437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH3)) = q11EdgeS005G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 2 3 q11EdgeS005G013082F04AtanH3 q11EdgeS005G013082F04AtanH2 q11EdgeS005G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_066fb60cedd702bd : q11EdgeS005G013082F04AtanH1 = N3.frac (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanH1_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 1 5 = q11EdgeS005G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH1 = N3.frac (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_066fb60cedd702bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH2 = N3.frac (19110629485635892649151425431474971067465409027682982678941112720439417437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f47047f926f78c2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-465253718739997900969 : Int) * (19110629485635892649151425431474971067465409027682982678941112720439417437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8891291435654352354833410923572156091406514122104680584207383392219141409000674972709177796453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH2) = N3.frac (-8891291435654352354833410923572156091406514122104680584207383392219141409000674972709177796453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8891291435654352354833410923572156091406514122104680584207383392219141409000674972709177796453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH2)) = N3.frac (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH2)) = q11EdgeS005G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 1 4 q11EdgeS005G013082F04AtanH2 q11EdgeS005G013082F04AtanH1 q11EdgeS005G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b959634215d82f3a : q11EdgeS005G013082F04AtanH0 = N3.frac (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanH0_exact : hsum (-q11EdgeS005G013082F04AtanDown ^ 2) 0 6 = q11EdgeS005G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge8 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (-465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082F04AtanH0 = N3.frac (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b959634215d82f3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F04AtanH1 = N3.frac (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_066fb60cedd702bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-465253718739997900969 : Int) * (9628081468285639183450830927458586798463764280104199808825296745649436262015373681576201800374427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4479500707451552792996883697869609807349244756132351789554365750498791218915804295122206017917051073570220738266119763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH1) = N3.frac (-4479500707451552792996883697869609807349244756132351789554365750498791218915804295122206017917051073570220738266119763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4479500707451552792996883697869609807349244756132351789554365750498791218915804295122206017917051073570220738266119763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH1)) = N3.frac (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F04AtanDown ^ 2)) * q11EdgeS005G013082F04AtanH1)) = q11EdgeS005G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F04AtanDown ^ 2) 0 5 q11EdgeS005G013082F04AtanH1 q11EdgeS005G013082F04AtanH0 q11EdgeS005G013082F04AtanH1_exact hBridge33
theorem q11EdgeS005G013082F04AtanP0_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_921a0d5bdb18e643 : q11EdgeS005G013082F04AtanP1 = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP1_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP1 = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_921a0d5bdb18e643
  have hBridge2 : q11EdgeS005G013082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP0 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465253718739997900969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (465253718739997900969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP0 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 0 q11EdgeS005G013082F04AtanP0 q11EdgeS005G013082F04AtanP1 q11EdgeS005G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_109712d17ff736bc : q11EdgeS005G013082F04AtanP2 = N3.frac (216461022801397074023642998922525931138961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP2_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP2 = N3.frac (216461022801397074023642998922525931138961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_109712d17ff736bc
  have hBridge2 : q11EdgeS005G013082F04AtanP1 = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_921a0d5bdb18e643
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465253718739997900969 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (216461022801397074023642998922525931138961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP1 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (216461022801397074023642998922525931138961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216461022801397074023642998922525931138961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (216461022801397074023642998922525931138961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP1 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 1 q11EdgeS005G013082F04AtanP1 q11EdgeS005G013082F04AtanP2 q11EdgeS005G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b671f249395eb35 : q11EdgeS005G013082F04AtanP3 = N3.frac (100709295820613466798457808091569317695095097601301375455553209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP3_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP3 = N3.frac (100709295820613466798457808091569317695095097601301375455553209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b671f249395eb35
  have hBridge2 : q11EdgeS005G013082F04AtanP2 = N3.frac (216461022801397074023642998922525931138961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_109712d17ff736bc
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216461022801397074023642998922525931138961 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (100709295820613466798457808091569317695095097601301375455553209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP2 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (100709295820613466798457808091569317695095097601301375455553209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100709295820613466798457808091569317695095097601301375455553209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (100709295820613466798457808091569317695095097601301375455553209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP2 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 2 q11EdgeS005G013082F04AtanP2 q11EdgeS005G013082F04AtanP3 q11EdgeS005G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe20971f84b30ad7 : q11EdgeS005G013082F04AtanP4 = N3.frac (46855374392226943984172101673486060066436103362112227941015278913963012814692159521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP4_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP4 = N3.frac (46855374392226943984172101673486060066436103362112227941015278913963012814692159521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe20971f84b30ad7
  have hBridge2 : q11EdgeS005G013082F04AtanP3 = N3.frac (100709295820613466798457808091569317695095097601301375455553209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b671f249395eb35
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100709295820613466798457808091569317695095097601301375455553209 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46855374392226943984172101673486060066436103362112227941015278913963012814692159521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP3 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (46855374392226943984172101673486060066436103362112227941015278913963012814692159521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46855374392226943984172101673486060066436103362112227941015278913963012814692159521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46855374392226943984172101673486060066436103362112227941015278913963012814692159521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP3 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 3 q11EdgeS005G013082F04AtanP3 q11EdgeS005G013082F04AtanP4 q11EdgeS005G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11c0269b74c6b460 : q11EdgeS005G013082F04AtanP5 = N3.frac (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP5_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP5 = N3.frac (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11c0269b74c6b460
  have hBridge2 : q11EdgeS005G013082F04AtanP4 = N3.frac (46855374392226943984172101673486060066436103362112227941015278913963012814692159521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe20971f84b30ad7
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46855374392226943984172101673486060066436103362112227941015278913963012814692159521 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP4 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP4 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 4 q11EdgeS005G013082F04AtanP4 q11EdgeS005G013082F04AtanP5 q11EdgeS005G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1bdc3d7dea43ec6 : q11EdgeS005G013082F04AtanP6 = N3.frac (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanP6_exact : (q11EdgeS005G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G013082F04AtanP6 = N3.frac (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a1bdc3d7dea43ec6
  have hBridge2 : q11EdgeS005G013082F04AtanP5 = N3.frac (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11c0269b74c6b460
  have hBridge3 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21569740813 : Int) * (-21569740813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465253718739997900969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F04AtanDown ^ 2) = (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanDown) := pow_two q11EdgeS005G013082F04AtanDown
  have hBridge10 : (q11EdgeS005G013082F04AtanDown ^ 2) = N3.frac (465253718739997900969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21799637178938454687778376113236308664709660748699583559343415608087672965607887670769795687441708475849 : Int) * (465253718739997900969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082F04AtanP5 * (q11EdgeS005G013082F04AtanDown ^ 2)) = N3.frac (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F04AtanP5 * (q11EdgeS005G013082F04AtanDown ^ 2)) = q11EdgeS005G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F04AtanDown ^ 2) 5 q11EdgeS005G013082F04AtanP5 q11EdgeS005G013082F04AtanP6 q11EdgeS005G013082F04AtanP5_exact hBridge19
def q11EdgeS005G013082F04AtanSeries : QI := ⟨((-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437 : Rat) / (45045 * 2 ^ 507)), ((-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082F04AtanShifted : QI := ⟨((370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G013082F04AtanPositive : QI := ⟨((2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G013082F04AtanValue : QI := ⟨((750434651661 : Rat) / 549755813888), ((375217325831 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3b3a8f110ab52bef : q11EdgeS005G013082F04AtanSeries.lo = N3.frac (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_491dad045f9b4c47 : q11EdgeS005G013082F04AtanSeries.hi = N3.frac (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanSeries_exact : atser q11EdgeS005G013082F04AtanRatio = q11EdgeS005G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082F04AtanRatio q11EdgeS005G013082F04AtanDown q11EdgeS005G013082F04AtanUp q11EdgeS005G013082F04AtanH0 q11EdgeS005G013082F04AtanP6 q11EdgeS005G013082F04AtanSeries
    q11EdgeS005G013082F04AtanDown_exact q11EdgeS005G013082F04AtanUp_exact q11EdgeS005G013082F04AtanH0_exact q11EdgeS005G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04AtanDown = N3.frac (-21569740813) (549755813888) := by simp only [q11EdgeS005G013082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F04AtanUp = N3.frac (-43139481625) (1099511627776) := by simp only [q11EdgeS005G013082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F04AtanH0 = N3.frac (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b959634215d82f3a
  have hBridge7 : q11EdgeS005G013082F04AtanP6 = N3.frac (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a1bdc3d7dea43ec6
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-21569740813 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21569740813 : Int) * (8733309393404988157322003048909978187607133735862285101294659179575032468828305620892105478665361841431707602392173396397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-188375220055483846094770073946983991676169363352377892696837249244604673838686054040593753012669156080542337823600838940037198050761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) = N3.frac (-188375220055483846094770073946983991676169363352377892696837249244604673838686054040593753012669156080542337823600838940037198050761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082F04AtanDown) = N3.frac (21569740813) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21569740813) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21569740813 : Int) * (10142362264683833090963647771278098200514062123214081075889978580760570115033026603625571569162204121772713122253476230197681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) = N3.frac (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat)) = N3.frac (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-188375220055483846094770073946983991676169363352377892696837249244604673838686054040593753012669156080542337823600838940037198050761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) - (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat))) = N3.frac (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-188375220055483846094770073946983991676169363352377892696837249244604673838686054040593753012669156080542337823600838940037198050761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (218768125280781983163438534831493683928650023359508199318915021291127085791375978775137264845810446462437712142811464773620302923654653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-740127918727151304629323573660784333170708363110570691555473994621963003901216056334028748158279515730150287851113871409701776162707017399980793953888277147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) + (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat))) = N3.frac (-740127918727151304629323573660784333170708363110570691555473994621963003901216056334028748158279515730150287851113871409701776162707017399980793953888277147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-43139481625 : Int) * 549755813888 - (-21569740813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082F04AtanUp - q11EdgeS005G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-740127918727151304629323573660784333170708363110570691555473994621963003901216056334028748158279515730150287851113871409701776162707017399980793953888277147 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) + (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F04AtanUp - q11EdgeS005G013082F04AtanDown)) = N3.frac (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082F04AtanSeries.lo = N3.frac (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b3a8f110ab52bef
  have hBridge53 : q11EdgeS005G013082F04AtanSeries.hi = N3.frac (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_491dad045f9b4c47
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) - (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat))) = q11EdgeS005G013082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082F04AtanDown * q11EdgeS005G013082F04AtanH0) + (((-q11EdgeS005G013082F04AtanDown) * q11EdgeS005G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F04AtanUp - q11EdgeS005G013082F04AtanDown)) = q11EdgeS005G013082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d2adcc6fae92de1b : q11EdgeS005G013082F04AtanShifted.lo = N3.frac (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06b2a876c87a3385 : q11EdgeS005G013082F04AtanShifted.hi = N3.frac (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanShifted_exact : atanS q11EdgeS005G013082F04AtanReduced = q11EdgeS005G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082F04AtanReduced q11EdgeS005G013082F04AtanRatio q11EdgeS005G013082F04AtanIndex q11EdgeS005G013082F04AtanSeries q11EdgeS005G013082F04AtanShifted
    q11EdgeS005G013082F04AtanIndex_exact q11EdgeS005G013082F04AtanRatio_exact q11EdgeS005G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F04AtanSeries.lo = N3.frac (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b3a8f110ab52bef
  have hBridge9 : q11EdgeS005G013082F04AtanSeries.hi = N3.frac (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_491dad045f9b4c47
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-740127918727151306145386681856603476493337409492821921181018656503354825181297153881539452692515048641851533232580265394395121312390468281169493214815022437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082F04AtanSeries.lo) = N3.frac (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-740127918709985879403617534834785303969532438276287780991955485650960718104545539979641987616492505425890644804129691220204246703682914120626113679032095387 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082F04AtanSeries.hi) = N3.frac (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082F04AtanShifted.lo = N3.frac (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2adcc6fae92de1b
  have hBridge21 : q11EdgeS005G013082F04AtanShifted.hi = N3.frac (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06b2a876c87a3385
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082F04AtanSeries.lo) = q11EdgeS005G013082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082F04AtanSeries.hi) = q11EdgeS005G013082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2bbe481e85c29545 : q11EdgeS005G013082F04AtanPositive.lo = N3.frac (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0bb895637395f2a : q11EdgeS005G013082F04AtanPositive.hi = N3.frac (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F04AtanPositive_exact : atanP q11EdgeS005G013082F04AtanMagnitude = q11EdgeS005G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082F04AtanMagnitude q11EdgeS005G013082F04AtanReduced q11EdgeS005G013082F04AtanShifted q11EdgeS005G013082F04AtanPositive
    q11EdgeS005G013082F04AtanReduced_exact q11EdgeS005G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04AtanMagnitude = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (1126596606271893552181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082F04AtanShifted.lo = N3.frac (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2adcc6fae92de1b
  have hBridge24 : q11EdgeS005G013082F04AtanShifted.hi = N3.frac (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06b2a876c87a3385
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (370359193105508240591203506641666556382214579956847719272238874543701200014045087754773292800199069433108585720724002538392117168202446483939936498486370526602411861630549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F04AtanShifted.hi) = N3.frac (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (370359193103871217926225830604394609435050095125104904601215274638765303182725853099495526203220025859816004623740227925921541127509335477147144319952155040295046541189547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F04AtanShifted.lo) = N3.frac (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082F04AtanPositive.lo = N3.frac (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bbe481e85c29545
  have hBridge46 : q11EdgeS005G013082F04AtanPositive.hi = N3.frac (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0bb895637395f2a
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F04AtanShifted.hi) = q11EdgeS005G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F04AtanShifted.lo) = q11EdgeS005G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082F04AtanValue_exact : atanI q11EdgeS005G013082F04AtanArgument = q11EdgeS005G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082F04AtanArgument q11EdgeS005G013082F04AtanMagnitude q11EdgeS005G013082F04AtanPositive q11EdgeS005G013082F04AtanValue
    q11EdgeS005G013082F04AtanMagnitude_exact q11EdgeS005G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04AtanArgument = N3.frac (1126596606271893552181) (235140544831250000000) := by simp only [q11EdgeS005G013082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (1126596606271893552181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F04AtanPositive.lo = N3.frac (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bbe481e85c29545
  have hBridge10 : q11EdgeS005G013082F04AtanPositive.hi = N3.frac (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0bb895637395f2a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1500869303322 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12046372263535475167752400936461295795984389885876585069389735335574170104190581324875738800279446234549566302630380041359014148367472976711088407491751962030907857043456 rfl
  have hInt13 : (2456956844304220388555887390314558841192179074087576909376172054005202261190142125698425675424884835777667394015342049025356566359596881568685035666871899022162837129109931 : Int) * 1099511627776 < ((1500869303322 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1787878919883458061633323403428763360107319332819321821208379547817384165577554600861609872879656500528898806335625764961206797876893849412048476109884248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G013082F04AtanPositive.lo) = N3.frac (1500869303322) 1099511627776 := root129_rdn_cert (1500869303322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1500869303324 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12046545087545964027810298392284312686567740210585269417613383438383436353822145881335830322443269755265995409074881537797068480340390334499558008271142237953751030693887 rfl
  have hInt17 : (2456956844305857411229864692812565755823348937941145847326712172523664150052850206769468233700272605261892403170725503371644384263481273300490656905532421120414000272137813 : Int) * 1099511627776 ≤ (1500869303324 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1787878747059447572773265505972940343216735982494613136860155899714574899327923036305149781357492677008182377229181263464768743544920932054260006509104857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G013082F04AtanPositive.hi) = N3.frac (1500869303324) 1099511627776 := root129_rup_cert (1500869303324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082F04AtanValue.lo = N3.frac (750434651661) (549755813888) := by simp only [q11EdgeS005G013082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082F04AtanValue.hi = N3.frac (375217325831) (274877906944) := by simp only [q11EdgeS005G013082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1500869303322 : Int) * 549755813888 = (750434651661 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082F04AtanPositive.lo) = q11EdgeS005G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1500869303324 : Int) * 274877906944 = (375217325831 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082F04AtanPositive.hi) = q11EdgeS005G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082F04 : EV := ⟨⟨((1411915995765 : Rat) / 274877906944), ((5647663983071 : Rat) / 1099511627776)⟩, ⟨((1854438370309 : Rat) / 1099511627776), ((3708876740621 : Rat) / 2199023255552)⟩, ⟨((750434651661 : Rat) / 549755813888), ((375217325831 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G013082F04AtU_exact : edge q11EdgeS005G013082F04U q11EdgeS005G013082Y = q11EdgeS005G013082F04 := by
  refine q11Edge082_exact q11EdgeS005G013082F04U q11EdgeS005G013082Y q11EdgeS005G013082F04LogArgument q11EdgeS005G013082F04AtanArgument q11EdgeS005G013082F04LogValue q11EdgeS005G013082F04AtanValue q11EdgeS005G013082F04
    q11EdgeS005G013082F04LogArgument_exact q11EdgeS005G013082F04AtanArgument_exact q11EdgeS005G013082F04LogValue_exact q11EdgeS005G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F04U = N3.frac (1126596606271893552181) (213081574157867845000) := by simp only [q11EdgeS005G013082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (1126596606271893552181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082F04LogValue.lo = N3.frac (1854438370309) (549755813888) := by simp only [q11EdgeS005G013082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082F04LogValue.hi = N3.frac (3708876740621) (1099511627776) := by simp only [q11EdgeS005G013082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1854438370309 : Int) * (1099511627776 : Int) = (1854438370309 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) = N3.frac (1854438370309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3708876740621 : Int) * (2199023255552 : Int) = (3708876740621 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) = N3.frac (3708876740621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082F04AtanValue.lo = N3.frac (750434651661) (549755813888) := by simp only [q11EdgeS005G013082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082F04AtanValue.hi = N3.frac (375217325831) (274877906944) := by simp only [q11EdgeS005G013082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1854438370309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (754926742533 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (754926742533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1126596606271893552181 : Int) * (754926742533 : Int) * (234285668451389730653439262720000 : Int) = (850497906121573356661728587614473 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (850497906121573356661728587614473) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (750434651661 : Int) * (1464285427821185816583995392 : Int) = (2205720160647710597215078125 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.lo) = N3.frac (2205720160647710597215078125) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((850497906121573356661728587614473 : Int) * 1464285427821185816583995392 + (2205720160647710597215078125 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (1203413131825207052216141087614473 : Int) * 234285668451389730653439262720000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.lo)) = N3.frac (1203413131825207052216141087614473) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3708876740621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1509853485069 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (1509853485069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1126596606271893552181 : Int) * (1509853485069 : Int) * (468571336902779461306878525440000 : Int) = (1700995812246526503142272855885489 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (1700995812246526503142272855885489) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (732142713910592908291997696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (375217325831 : Int) * (732142713910592908291997696 : Int) = (1102860080325324927012734375 : Int) * 42616314831573569 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.hi) = N3.frac (1102860080325324927012734375) (732142713910592908291997696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (732142713910592908291997696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1700995812246526503142272855885489 : Int) * 732142713910592908291997696 + (1102860080325324927012734375 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (2406826263654734456430422855885489 : Int) * 468571336902779461306878525440000 * 732142713910592908291997696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.hi)) = N3.frac (2406826263654734456430422855885489) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (5647663983060 : Int) * 234285668451389730653439262720000 ≤ (1203413131825207052216141087614473 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1203413131825207052216141087614473 : Int) * 1099511627776 < ((5647663983060 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.lo))) = N3.frac (5647663983060) 1099511627776 := root129_rdn_cert (5647663983060 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt83 : ((5647663983071 : Int)-1) * 468571336902779461306878525440000 < (2406826263654734456430422855885489 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2406826263654734456430422855885489 : Int) * 1099511627776 ≤ (5647663983071 : Int) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.hi))) = N3.frac (5647663983071) 1099511627776 := root129_rup_cert (5647663983071 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082F04.g.lo = N3.frac (1411915995765) (274877906944) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5647663983060 : Int) * 274877906944 = (1411915995765 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.lo))) = q11EdgeS005G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082F04.g.hi = N3.frac (5647663983071) (1099511627776) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5647663983071 : Int) * 1099511627776 = (5647663983071 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F04AtanValue.hi))) = q11EdgeS005G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082F04.l.lo = N3.frac (1854438370309) (1099511627776) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1854438370309 : Int) * 1099511627776 = (1854438370309 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.lo) = q11EdgeS005G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082F04.l.hi = N3.frac (3708876740621) (2199023255552) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3708876740621 : Int) * 2199023255552 = (3708876740621 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F04LogValue.hi) = q11EdgeS005G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082F04.a.lo = N3.frac (750434651661) (549755813888) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (750434651661 : Int) * 549755813888 = (750434651661 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082F04AtanValue.lo = q11EdgeS005G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082F04.a.hi = N3.frac (375217325831) (274877906944) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (375217325831 : Int) * 274877906944 = (375217325831 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082F04AtanValue.hi = q11EdgeS005G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082F04_exact : edge (q11EdgeS005G013082X + frequencyEdge 4) q11EdgeS005G013082Y = q11EdgeS005G013082F04 := by
  rw [q11EdgeS005G013082F04U_exact]
  exact q11EdgeS005G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
