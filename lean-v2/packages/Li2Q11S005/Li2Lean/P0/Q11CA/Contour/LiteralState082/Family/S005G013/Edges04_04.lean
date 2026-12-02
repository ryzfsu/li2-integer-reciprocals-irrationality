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

def q11EdgeS005G013082P04U : Rat := ((7918341943087365931 : Rat) / 213081574157867845000)
def q11EdgeS005G013082P04LogArgument : Rat := ((55353775962664747692857223220671899496761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082P04AtanArgument : Rat := ((78399425179082831 : Rat) / 2328124206250000000)
theorem q11EdgeS005G013082P04U_exact : q11EdgeS005G013082X - pinnedEdge 4 = q11EdgeS005G013082P04U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (24 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (7918341943087365931 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 4) = N3.frac (7918341943087365931) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P04U = N3.frac (7918341943087365931) (213081574157867845000) := by simp only [q11EdgeS005G013082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7918341943087365931 : Int) * 213081574157867845000 = (7918341943087365931 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 4) = q11EdgeS005G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P04LogArgument_exact : q11EdgeS005G013082P04U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P04LogArgument := by
  have hBridge1 : q11EdgeS005G013082P04U = N3.frac (7918341943087365931) (213081574157867845000) := by simp only [q11EdgeS005G013082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7918341943087365931 : Int) * (7918341943087365931 : Int) * (45403757245594933818098316484944025000000 : Int) = (62700139127656601880660720671899496761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04U * q11EdgeS005G013082P04U) = N3.frac (62700139127656601880660720671899496761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04U ^ 2) = (q11EdgeS005G013082P04U * q11EdgeS005G013082P04U) := pow_two q11EdgeS005G013082P04U
  have hBridge8 : (q11EdgeS005G013082P04U ^ 2) = N3.frac (62700139127656601880660720671899496761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((62700139127656601880660720671899496761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P04U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P04LogArgument = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 = (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P04U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P04AtanArgument_exact : q11EdgeS005G013082P04U / q11EdgeS005G013082Y = q11EdgeS005G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P04U = N3.frac (7918341943087365931) (213081574157867845000) := by simp only [q11EdgeS005G013082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7918341943087365931 : Int) * 42616314831573569 * (2328124206250000000 : Int) = (78399425179082831 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04U / q11EdgeS005G013082Y) = N3.frac (78399425179082831) (2328124206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P04AtanArgument = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78399425179082831 : Int) * 2328124206250000000 = (78399425179082831 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P04U / q11EdgeS005G013082Y) = q11EdgeS005G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P04LogK : Int := 0
def q11EdgeS005G013082P04LogDown : Rat := ((335116100541 : Rat) / 274877906944)
def q11EdgeS005G013082P04LogUp : Rat := ((1340464402165 : Rat) / 1099511627776)
def q11EdgeS005G013082P04LogY : Rat := ((60238193597 : Rat) / 609994007485)
theorem q11EdgeS005G013082P04LogK_exact : logRed q11EdgeS005G013082P04LogArgument = q11EdgeS005G013082P04LogK := by
  have hBridge1 : q11EdgeS005G013082P04LogArgument = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5704252273965264535292222113113047384841 : Int) * 55353775962664747692857223220671899496761 + (-6954312188298654346150720350153384296600 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P04LogArgument.num = (55353775962664747692857223220671899496761 : Int) ∧ q11EdgeS005G013082P04LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (5704252273965264535292222113113047384841) (-6954312188298654346150720350153384296600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 55353775962664747692857223220671899496761 := by decide +kernel
  have hInt6 : (55353775962664747692857223220671899496761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 55353775962664747692857223220671899496761 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55353775962664747692857223220671899496761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P04LogArgument / pow2z (0 : Int)) = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (55353775962664747692857223220671899496761 : Int) * 3 ≤ (4 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 45403757245594933818098316484944025000000 ≤ (55353775962664747692857223220671899496761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55353775962664747692857223220671899496761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P04LogDown_exact : rdn (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK) = q11EdgeS005G013082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogArgument = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55353775962664747692857223220671899496761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK) = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : (1340464402164 : Int) * 45403757245594933818098316484944025000000 ≤ (55353775962664747692857223220671899496761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (55353775962664747692857223220671899496761 : Int) * 1099511627776 < ((1340464402164 : Int)+1) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK)) = N3.frac (1340464402164) 1099511627776 := root129_rdn_cert (1340464402164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P04LogDown = N3.frac (335116100541) (274877906944) := by simp only [q11EdgeS005G013082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1340464402164 : Int) * 274877906944 = (335116100541 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK)) = q11EdgeS005G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P04LogUp_exact : rup (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK) = q11EdgeS005G013082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogArgument = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55353775962664747692857223220671899496761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (55353775962664747692857223220671899496761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK) = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : ((1340464402165 : Int)-1) * 45403757245594933818098316484944025000000 < (55353775962664747692857223220671899496761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (55353775962664747692857223220671899496761 : Int) * 1099511627776 ≤ (1340464402165 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK)) = N3.frac (1340464402165) 1099511627776 := root129_rup_cert (1340464402165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P04LogUp = N3.frac (1340464402165) (1099511627776) := by simp only [q11EdgeS005G013082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1340464402165 : Int) * 1099511627776 = (1340464402165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P04LogArgument / pow2z q11EdgeS005G013082P04LogK)) = q11EdgeS005G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P04LogY_exact : logCoordinate q11EdgeS005G013082P04LogDown = q11EdgeS005G013082P04LogY := by
  have hBridge1 : q11EdgeS005G013082P04LogDown = N3.frac (335116100541) (274877906944) := by simp only [q11EdgeS005G013082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((335116100541 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (60238193597 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P04LogDown - (1 : Rat)) = N3.frac (60238193597) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((335116100541 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (609994007485 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P04LogDown + (1 : Rat)) = N3.frac (609994007485) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60238193597 : Int) * 274877906944 * (609994007485 : Int) = (60238193597 : Int) * 274877906944 * (609994007485 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P04LogDown - (1 : Rat)) / (q11EdgeS005G013082P04LogDown + (1 : Rat))) = N3.frac (60238193597) (609994007485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P04LogDown = ((q11EdgeS005G013082P04LogDown - (1 : Rat)) / (q11EdgeS005G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P04LogDown = N3.frac (60238193597) (609994007485) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60238193597 : Int) * 609994007485 = (60238193597 : Int) * 609994007485 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P04LogDown = q11EdgeS005G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P04LogH0 : Rat := ((4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412 : Rat) / 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125)
def q11EdgeS005G013082P04LogH1 : Rat := ((4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343 : Rat) / 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125)
def q11EdgeS005G013082P04LogH2 : Rat := ((7190420464926213746731346005247889797103483927524699644142305208111152352 : Rat) / 35701515013611116887440361964465177712352637792174937593364850726003078125)
def q11EdgeS005G013082P04LogH3 : Rat := ((13811638147712525268299665998931709804266907193503 : Rat) / 95947907747064778861667771438673771257937556333125)
def q11EdgeS005G013082P04LogH4 : Rat := ((4125677340554179462463156 : Rat) / 36837176227593413366497275)
def q11EdgeS005G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P04LogP1 : Rat := ((3628639967829651798409 : Rat) / 372092689167610236025225)
def q11EdgeS005G013082P04LogP2 : Rat := ((13167028016130776438488970931609287974931281 : Rat) / 138452969331983807881194475380481632406836300625)
def q11EdgeS005G013082P04LogP3 : Rat := ((47778404116864904556727583145064584674169510228037441989840131929 : Rat) / 51517337681978523647100089414812666251591107925216360163585643183265625)
def q11EdgeS005G013082P04LogP4 : Rat := ((173370626777572770314851064403882089061146066353651339425983894099581083304296672300961 : Rat) / 19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625)
def q11EdgeS005G013082P04LogP5 : Rat := ((629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049 : Rat) / 7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625)
def q11EdgeS005G013082P04LogP6 : Rat := ((2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041 : Rat) / 2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625)
theorem q11EdgeS005G013082P04LogH6_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 6 0 = q11EdgeS005G013082P04LogH6 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P04LogH5_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 5 1 = q11EdgeS005G013082P04LogH5 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 372092689167610236025225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH6)) = q11EdgeS005G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 5 0 q11EdgeS005G013082P04LogH6 q11EdgeS005G013082P04LogH5 q11EdgeS005G013082P04LogH6_exact hBridge32
theorem q11EdgeS005G013082P04LogH4_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 4 2 = q11EdgeS005G013082P04LogH4 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH4 = N3.frac (4125677340554179462463156) (36837176227593413366497275) := by simp only [q11EdgeS005G013082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4093019580843712596277475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (1 : Int) * (4093019580843712596277475 : Int) = (3628639967829651798409 : Int) * 372092689167610236025225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH5) = N3.frac (3628639967829651798409) (4093019580843712596277475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4093019580843712596277475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36837176227593413366497275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4093019580843712596277475 + (3628639967829651798409 : Int) * 9) * (36837176227593413366497275 : Int) = (4125677340554179462463156 : Int) * 9 * 4093019580843712596277475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH5)) = N3.frac (4125677340554179462463156) (36837176227593413366497275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36837176227593413366497275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36837176227593413366497275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4125677340554179462463156 : Int) * 36837176227593413366497275 = (4125677340554179462463156 : Int) * 36837176227593413366497275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH5)) = q11EdgeS005G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 4 1 q11EdgeS005G013082P04LogH5 q11EdgeS005G013082P04LogH4 q11EdgeS005G013082P04LogH5_exact hBridge32
theorem q11EdgeS005G013082P04LogH3_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 3 3 = q11EdgeS005G013082P04LogH3 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH3 = N3.frac (13811638147712525268299665998931709804266907193503) (95947907747064778861667771438673771257937556333125) := by simp only [q11EdgeS005G013082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH4 = N3.frac (4125677340554179462463156) (36837176227593413366497275) := by simp only [q11EdgeS005G013082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36837176227593413366497275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13706843963866396980238253062667681608276793761875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (4125677340554179462463156 : Int) * (13706843963866396980238253062667681608276793761875 : Int) = (14970597692304041151630419466289742284301918804 : Int) * 372092689167610236025225 * 36837176227593413366497275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH4) = N3.frac (14970597692304041151630419466289742284301918804) (13706843963866396980238253062667681608276793761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13706843963866396980238253062667681608276793761875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (95947907747064778861667771438673771257937556333125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13706843963866396980238253062667681608276793761875 + (14970597692304041151630419466289742284301918804 : Int) * 7) * (95947907747064778861667771438673771257937556333125 : Int) = (13811638147712525268299665998931709804266907193503 : Int) * 7 * 13706843963866396980238253062667681608276793761875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH4)) = N3.frac (13811638147712525268299665998931709804266907193503) (95947907747064778861667771438673771257937556333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95947907747064778861667771438673771257937556333125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (95947907747064778861667771438673771257937556333125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13811638147712525268299665998931709804266907193503 : Int) * 95947907747064778861667771438673771257937556333125 = (13811638147712525268299665998931709804266907193503 : Int) * 95947907747064778861667771438673771257937556333125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH4)) = q11EdgeS005G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 3 2 q11EdgeS005G013082P04LogH4 q11EdgeS005G013082P04LogH3 q11EdgeS005G013082P04LogH4_exact hBridge32
theorem q11EdgeS005G013082P04LogH2_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 2 4 = q11EdgeS005G013082P04LogH2 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH2 = N3.frac (7190420464926213746731346005247889797103483927524699644142305208111152352) (35701515013611116887440361964465177712352637792174937593364850726003078125) := by simp only [q11EdgeS005G013082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH3 = N3.frac (13811638147712525268299665998931709804266907193503) (95947907747064778861667771438673771257937556333125) := by simp only [q11EdgeS005G013082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (95947907747064778861667771438673771257937556333125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (13811638147712525268299665998931709804266907193503 : Int) * (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) = (50117462203990369243273612354854254632956369089712125469335062910536727 : Int) * 372092689167610236025225 * 95947907747064778861667771438673771257937556333125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH3) = N3.frac (50117462203990369243273612354854254632956369089712125469335062910536727) (35701515013611116887440361964465177712352637792174937593364850726003078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35701515013611116887440361964465177712352637792174937593364850726003078125 + (50117462203990369243273612354854254632956369089712125469335062910536727 : Int) * 5) * (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) = (7190420464926213746731346005247889797103483927524699644142305208111152352 : Int) * 5 * 35701515013611116887440361964465177712352637792174937593364850726003078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH3)) = N3.frac (7190420464926213746731346005247889797103483927524699644142305208111152352) (35701515013611116887440361964465177712352637792174937593364850726003078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7190420464926213746731346005247889797103483927524699644142305208111152352 : Int) * 35701515013611116887440361964465177712352637792174937593364850726003078125 = (7190420464926213746731346005247889797103483927524699644142305208111152352 : Int) * 35701515013611116887440361964465177712352637792174937593364850726003078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH3)) = q11EdgeS005G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 2 3 q11EdgeS005G013082P04LogH3 q11EdgeS005G013082P04LogH2 q11EdgeS005G013082P04LogH3_exact hBridge32
theorem q11EdgeS005G013082P04LogH1_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 1 5 = q11EdgeS005G013082P04LogH1 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH1 = N3.frac (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343) (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125) := by simp only [q11EdgeS005G013082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH2 = N3.frac (7190420464926213746731346005247889797103483927524699644142305208111152352) (35701515013611116887440361964465177712352637792174937593364850726003078125) := by simp only [q11EdgeS005G013082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35701515013611116887440361964465177712352637792174937593364850726003078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (7190420464926213746731346005247889797103483927524699644142305208111152352 : Int) * (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) = (26091447084531526177417088868811083918808372336377404067955739789194605841121636946806190207968 : Int) * 372092689167610236025225 * 35701515013611116887440361964465177712352637792174937593364850726003078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH2) = N3.frac (26091447084531526177417088868811083918808372336377404067955739789194605841121636946806190207968) (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 + (26091447084531526177417088868811083918808372336377404067955739789194605841121636946806190207968 : Int) * 3) * (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) = (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343 : Int) * 3 * 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH2)) = N3.frac (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343) (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343 : Int) * 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 = (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343 : Int) * 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH2)) = q11EdgeS005G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 1 4 q11EdgeS005G013082P04LogH2 q11EdgeS005G013082P04LogH1 q11EdgeS005G013082P04LogH2_exact hBridge32
theorem q11EdgeS005G013082P04LogH0_exact : hsum (q11EdgeS005G013082P04LogY ^ 2) 0 6 = q11EdgeS005G013082P04LogH0 := by
  have hBridge1 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge8 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P04LogH0 = N3.frac (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412) (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125) := by simp only [q11EdgeS005G013082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P04LogH1 = N3.frac (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343) (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125) := by simp only [q11EdgeS005G013082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3628639967829651798409 : Int) * (4454182356675322006454239702347802867294567270015175914363079538568812948138156218887177905442343 : Int) * (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) = (16162624123433743077871804929301355493317887466407892523317159960924542556326337433966760566720567225843650618608632287 : Int) * 372092689167610236025225 * 13284272728772371440830467840436975350127276693036395530885371396338855026891103745821115145703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH1) = N3.frac (16162624123433743077871804929301355493317887466407892523317159960924542556326337433966760566720567225843650618608632287) (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 + (16162624123433743077871804929301355493317887466407892523317159960924542556326337433966760566720567225843650618608632287 : Int) * 1) * (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) = (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412 : Int) * 1 * 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH1)) = N3.frac (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412) (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412 : Int) * 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 = (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412 : Int) * 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P04LogY ^ 2) * q11EdgeS005G013082P04LogH1)) = q11EdgeS005G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 0 5 q11EdgeS005G013082P04LogH1 q11EdgeS005G013082P04LogH0 q11EdgeS005G013082P04LogH1_exact hBridge32
theorem q11EdgeS005G013082P04LogP0_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P04LogP0 := by
  have hBridge1 : q11EdgeS005G013082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P04LogP1_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P04LogP1 := by
  have hBridge1 : q11EdgeS005G013082P04LogP1 = N3.frac (3628639967829651798409) (372092689167610236025225) := by simp only [q11EdgeS005G013082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3628639967829651798409 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 1 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP0 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3628639967829651798409 : Int) * 372092689167610236025225 = (3628639967829651798409 : Int) * 372092689167610236025225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP0 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 0 q11EdgeS005G013082P04LogP0 q11EdgeS005G013082P04LogP1 q11EdgeS005G013082P04LogP0_exact hBridge19
theorem q11EdgeS005G013082P04LogP2_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P04LogP2 := by
  have hBridge1 : q11EdgeS005G013082P04LogP2 = N3.frac (13167028016130776438488970931609287974931281) (138452969331983807881194475380481632406836300625) := by simp only [q11EdgeS005G013082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP1 = N3.frac (3628639967829651798409) (372092689167610236025225) := by simp only [q11EdgeS005G013082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (138452969331983807881194475380481632406836300625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3628639967829651798409 : Int) * (3628639967829651798409 : Int) * (138452969331983807881194475380481632406836300625 : Int) = (13167028016130776438488970931609287974931281 : Int) * 372092689167610236025225 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP1 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (13167028016130776438488970931609287974931281) (138452969331983807881194475380481632406836300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138452969331983807881194475380481632406836300625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (138452969331983807881194475380481632406836300625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13167028016130776438488970931609287974931281 : Int) * 138452969331983807881194475380481632406836300625 = (13167028016130776438488970931609287974931281 : Int) * 138452969331983807881194475380481632406836300625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP1 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 1 q11EdgeS005G013082P04LogP1 q11EdgeS005G013082P04LogP2 q11EdgeS005G013082P04LogP1_exact hBridge19
theorem q11EdgeS005G013082P04LogP3_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P04LogP3 := by
  have hBridge1 : q11EdgeS005G013082P04LogP3 = N3.frac (47778404116864904556727583145064584674169510228037441989840131929) (51517337681978523647100089414812666251591107925216360163585643183265625) := by simp only [q11EdgeS005G013082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP2 = N3.frac (13167028016130776438488970931609287974931281) (138452969331983807881194475380481632406836300625) := by simp only [q11EdgeS005G013082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (138452969331983807881194475380481632406836300625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51517337681978523647100089414812666251591107925216360163585643183265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13167028016130776438488970931609287974931281 : Int) * (3628639967829651798409 : Int) * (51517337681978523647100089414812666251591107925216360163585643183265625 : Int) = (47778404116864904556727583145064584674169510228037441989840131929 : Int) * 138452969331983807881194475380481632406836300625 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP2 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (47778404116864904556727583145064584674169510228037441989840131929) (51517337681978523647100089414812666251591107925216360163585643183265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51517337681978523647100089414812666251591107925216360163585643183265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51517337681978523647100089414812666251591107925216360163585643183265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47778404116864904556727583145064584674169510228037441989840131929 : Int) * 51517337681978523647100089414812666251591107925216360163585643183265625 = (47778404116864904556727583145064584674169510228037441989840131929 : Int) * 51517337681978523647100089414812666251591107925216360163585643183265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP2 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 2 q11EdgeS005G013082P04LogP2 q11EdgeS005G013082P04LogP3 q11EdgeS005G013082P04LogP2_exact hBridge19
theorem q11EdgeS005G013082P04LogP4_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P04LogP4 := by
  have hBridge1 : q11EdgeS005G013082P04LogP4 = N3.frac (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961) (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625) := by simp only [q11EdgeS005G013082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP3 = N3.frac (47778404116864904556727583145064584674169510228037441989840131929) (51517337681978523647100089414812666251591107925216360163585643183265625) := by simp only [q11EdgeS005G013082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (51517337681978523647100089414812666251591107925216360163585643183265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47778404116864904556727583145064584674169510228037441989840131929 : Int) * (3628639967829651798409 : Int) * (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 : Int) = (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961 : Int) * 51517337681978523647100089414812666251591107925216360163585643183265625 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP3 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961) (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961 : Int) * 19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 = (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961 : Int) * 19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP3 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 3 q11EdgeS005G013082P04LogP3 q11EdgeS005G013082P04LogP4 q11EdgeS005G013082P04LogP3_exact hBridge19
theorem q11EdgeS005G013082P04LogP5_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P04LogP5 := by
  have hBridge1 : q11EdgeS005G013082P04LogP5 = N3.frac (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049) (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625) := by simp only [q11EdgeS005G013082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP4 = N3.frac (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961) (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625) := by simp only [q11EdgeS005G013082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173370626777572770314851064403882089061146066353651339425983894099581083304296672300961 : Int) * (3628639967829651798409 : Int) * (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 : Int) = (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049 : Int) * 19169224716843248832367197460948016378250038518090036841104432029348997152801015506235375390625 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP4 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049) (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049 : Int) * 7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 = (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049 : Int) * 7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP4 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 4 q11EdgeS005G013082P04LogP4 q11EdgeS005G013082P04LogP5 q11EdgeS005G013082P04LogP4_exact hBridge19
theorem q11EdgeS005G013082P04LogP6_exact : (q11EdgeS005G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P04LogP6 := by
  have hBridge1 : q11EdgeS005G013082P04LogP6 = N3.frac (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041) (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625) := by simp only [q11EdgeS005G013082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P04LogP5 = N3.frac (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049) (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625) := by simp only [q11EdgeS005G013082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge10 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge9.trans hBridge8
  have hInt11 : (7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (629099585572778225912688527268002053066396781906456946941150875186554620319113777433295115479653429748971049 : Int) * (3628639967829651798409 : Int) * (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 : Int) = (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041 : Int) * 7132728374148426328742294543920281260283658311392464888483132409423224802441077378730451819241257997541035781728515625 * 372092689167610236025225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P04LogP5 * (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041) (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041 : Int) * 2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 = (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041 : Int) * 2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P04LogP5 * (q11EdgeS005G013082P04LogY ^ 2)) = q11EdgeS005G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04LogY ^ 2) 5 q11EdgeS005G013082P04LogP5 q11EdgeS005G013082P04LogP6 q11EdgeS005G013082P04LogP5_exact hBridge19
def q11EdgeS005G013082P04LogPositive : QI := ⟨((108934123445 : Rat) / 549755813888), ((54467061723 : Rat) / 274877906944)⟩
theorem q11EdgeS005G013082P04LogPositive_exact : logPos q11EdgeS005G013082P04LogArgument q11EdgeS005G013082P04LogK = q11EdgeS005G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P04LogArgument q11EdgeS005G013082P04LogK q11EdgeS005G013082P04LogDown q11EdgeS005G013082P04LogUp q11EdgeS005G013082P04LogY q11EdgeS005G013082P04LogH0 q11EdgeS005G013082P04LogP6 q11EdgeS005G013082P04LogPositive
    q11EdgeS005G013082P04LogDown_exact q11EdgeS005G013082P04LogUp_exact q11EdgeS005G013082P04LogY_exact q11EdgeS005G013082P04LogH0_exact q11EdgeS005G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04LogDown = N3.frac (335116100541) (274877906944) := by simp only [q11EdgeS005G013082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P04LogUp = N3.frac (1340464402165) (1099511627776) := by simp only [q11EdgeS005G013082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P04LogY = N3.frac (60238193597) (609994007485) := by simp only [q11EdgeS005G013082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P04LogH0 = N3.frac (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412) (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125) := by simp only [q11EdgeS005G013082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P04LogP6 = N3.frac (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041) (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625) := by simp only [q11EdgeS005G013082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (335116100541 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (609994007485 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 609994007485 ≤ (60238193597 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60238193597 : Int) * (4959143387408293188896281923866056268869893097261386060242127919691219330647992960894169871300912359521781447356469960412 : Int) * (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) = (298729839445983137196070721283335112221080104797525324009422406321598538500562555437836254936028932955603137164181901345812981881964 : Int) * 609994007485 * 4942980763284859445818410118936754913376575209794978167718810759730294788091666623460203110734191792295937796737861328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0) = N3.frac (298729839445983137196070721283335112221080104797525324009422406321598538500562555437836254936028932955603137164181901345812981881964) (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (298729839445983137196070721283335112221080104797525324009422406321598538500562555437836254936028932955603137164181901345812981881964 : Int) * (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) = (597459678891966274392141442566670224442160209595050648018844812643197077001125110875672509872057865911206274328363802691625963763928 : Int) * 1 * 3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) = N3.frac (597459678891966274392141442566670224442160209595050648018844812643197077001125110875672509872057865911206274328363802691625963763928) (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1618946105570761676224725755171838203472337982867766481524604486120890946235626335504784816143717442930287437785996570498211770798111241373785616455078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60238193597 : Int) * (2282775899954453260322948687950020092054941806352792476229720620318017991405175880939058251459973463088272928166594155220125261041 : Int) * (1618946105570761676224725755171838203472337982867766481524604486120890946235626335504784816143717442930287437785996570498211770798111241373785616455078125 : Int) = (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 609994007485 * 2654036081839004324074955474104329681605770410936132086000281678850583087766456593954788424791270214735931632913681606932699244430039306640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) = N3.frac (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477) (1618946105570761676224725755171838203472337982867766481524604486120890946235626335504784816143717442930287437785996570498211770798111241373785616455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (609994007485 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (60238193597 : Int) * (60238193597 : Int) * (372092689167610236025225 : Int) = (3628639967829651798409 : Int) * 609994007485 * 609994007485 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) = N3.frac (3628639967829651798409) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P04LogY ^ 2) = (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogY) := pow_two q11EdgeS005G013082P04LogY
  have hBridge38 : (q11EdgeS005G013082P04LogY ^ 2) = N3.frac (3628639967829651798409) (372092689167610236025225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 372092689167610236025225 - (3628639967829651798409 : Int) * 1) * (372092689167610236025225 : Int) = (368464049199780584226816 : Int) * 1 * 372092689167610236025225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2)) = N3.frac (368464049199780584226816) (372092689167610236025225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1618946105570761676224725755171838203472337982867766481524604486120890946235626335504784816143717442930287437785996570498211770798111241373785616455078125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (372092689167610236025225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1603158177682208051906551426314478513086057040664279764988148798123709396743076088705930795317341679000265086038189221245645883979672340502937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (368464049199780584226816 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 372092689167610236025225 * (1603158177682208051906551426314478513086057040664279764988148798123709396743076088705930795317341679000265086038189221245645883979672340502937600000000000 : Int) = (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 1618946105570761676224725755171838203472337982867766481524604486120890946235626335504784816143717442930287437785996570498211770798111241373785616455078125 * (368464049199780584226816 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))) = N3.frac (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477) (1603158177682208051906551426314478513086057040664279764988148798123709396743076088705930795317341679000265086038189221245645883979672340502937600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1603158177682208051906551426314478513086057040664279764988148798123709396743076088705930795317341679000265086038189221245645883979672340502937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * (801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 : Int) = (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 1 * 1603158177682208051906551426314478513086057040664279764988148798123709396743076088705930795317341679000265086038189221245645883979672340502937600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2)))) = N3.frac (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477) (801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1340464402165 : Int) * 274877906944 - (335116100541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1340464402164 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (335116100541 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1340464402164 : Int) = (1 : Int) * 1099511627776 * (335116100541 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) / q11EdgeS005G013082P04LogDown) = N3.frac (1) (1340464402164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((597459678891966274392141442566670224442160209595050648018844812643197077001125110875672509872057865911206274328363802691625963763928 : Int) * 801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 - (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625) * (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Int) = (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021 : Int) * 3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 * 801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) = N3.frac (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021) (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021 : Int) * 1 + (0 : Int) * 185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000) * (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Int) = (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021 : Int) * 185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogK : Rat) * L2.lo)) = N3.frac (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021) (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((597459678891966274392141442566670224442160209595050648018844812643197077001125110875672509872057865911206274328363802691625963763928 : Int) * 801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 + (137510296600022258977621621806630451365245346091648397664690931371939699473594066783842013110306189365993918147273372990278573625177919754477 : Int) * 3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625) * (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) = (7338080417277505333535466343122857727087363225044698556677168157287210546131721500905058716230237227649168147479003613321553749373489611638023505593693279 : Int) * 3015188644717395565979728214041506616871841145147343357754879835946219975548444579177107812928812871995193845718409391571173291015625 * 801579088841104025953275713157239256543028520332139882494074399061854698371538044352965397658670839500132543019094610622822941989836170251468800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) = N3.frac (7338080417277505333535466343122857727087363225044698556677168157287210546131721500905058716230237227649168147479003613321553749373489611638023505593693279) (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1340464402164 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((7338080417277505333535466343122857727087363225044698556677168157287210546131721500905058716230237227649168147479003613321553749373489611638023505593693279 : Int) * 1340464402164 + (1 : Int) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000) * (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) = (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279 : Int) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 * 1340464402164 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) / q11EdgeS005G013082P04LogDown)) = N3.frac (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279) (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279 : Int) * 1 + (0 : Int) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000) * (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Int) = (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279 : Int) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) / q11EdgeS005G013082P04LogDown)) + ((q11EdgeS005G013082P04LogK : Rat) * L2.hi)) = N3.frac (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279) (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 : Nat) := by decide +kernel
  have hInt113 : (217868246890 : Int) * 185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 ≤ (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (36690402086323996910648121431966627446162152856692749433491499226714965520364771363368493122297051128188879277907928876423728448545939357175285329041898021 : Int) * 1099511627776 < ((217868246890 : Int)+1) * 185164769522295029995206689739322268261439588196724312856131186183288435323825288245535006859152963924530617437410855053872099599652155328089292800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogK : Rat) * L2.lo))) = N3.frac (217868246890) 1099511627776 := root129_rdn_cert (217868246890 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 : Nat) := by decide +kernel
  have hInt117 : ((217868246892 : Int)-1) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 < (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7338080417305132291658840800974971525227686977377567163699493552109269291475292402259304026376870103699078200303159755906174630358956165966046545593693279 : Int) * 1099511627776 ≤ (217868246892 : Int) * 37032953904459005999041337947864453652287917639344862571226237236657687064765057649107001371830592784906123487482171010774419919930431065617858560000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) / q11EdgeS005G013082P04LogDown)) + ((q11EdgeS005G013082P04LogK : Rat) * L2.hi))) = N3.frac (217868246892) 1099511627776 := root129_rup_cert (217868246892 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P04LogPositive.lo = N3.frac (108934123445) (549755813888) := by simp only [q11EdgeS005G013082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P04LogPositive.hi = N3.frac (54467061723) (274877906944) := by simp only [q11EdgeS005G013082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (217868246890 : Int) * 549755813888 = (108934123445 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogK : Rat) * L2.lo))) = q11EdgeS005G013082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (217868246892 : Int) * 274877906944 = (54467061723 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P04LogY * q11EdgeS005G013082P04LogP6) / ((1 : Rat) - (q11EdgeS005G013082P04LogY ^ 2))))) + ((q11EdgeS005G013082P04LogUp - q11EdgeS005G013082P04LogDown) / q11EdgeS005G013082P04LogDown)) + ((q11EdgeS005G013082P04LogK : Rat) * L2.hi))) = q11EdgeS005G013082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P04LogValue : QI := ⟨((108934123445 : Rat) / 549755813888), ((54467061723 : Rat) / 274877906944)⟩
theorem q11EdgeS005G013082P04LogValue_exact : logI q11EdgeS005G013082P04LogArgument = q11EdgeS005G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P04LogArgument q11EdgeS005G013082P04LogK q11EdgeS005G013082P04LogPositive q11EdgeS005G013082P04LogValue q11EdgeS005G013082P04LogK_exact q11EdgeS005G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04LogArgument = N3.frac (55353775962664747692857223220671899496761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (55353775962664747692857223220671899496761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P04LogPositive.lo = N3.frac (108934123445) (549755813888) := by simp only [q11EdgeS005G013082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P04LogPositive.hi = N3.frac (54467061723) (274877906944) := by simp only [q11EdgeS005G013082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P04LogValue.lo = N3.frac (108934123445) (549755813888) := by simp only [q11EdgeS005G013082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P04LogValue.hi = N3.frac (54467061723) (274877906944) := by simp only [q11EdgeS005G013082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (108934123445 : Int) * 549755813888 = (108934123445 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P04LogPositive.lo = q11EdgeS005G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54467061723 : Int) * 274877906944 = (54467061723 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P04LogPositive.hi = q11EdgeS005G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P04AtanMagnitude : Rat := ((78399425179082831 : Rat) / 2328124206250000000)
def q11EdgeS005G013082P04AtanReduced : Rat := ((78399425179082831 : Rat) / 2328124206250000000)
def q11EdgeS005G013082P04AtanRatio : Rat := ((78399425179082831 : Rat) / 2328124206250000000)
def q11EdgeS005G013082P04AtanDown : Rat := ((18512989849 : Rat) / 549755813888)
def q11EdgeS005G013082P04AtanUp : Rat := ((37025979699 : Rat) / 1099511627776)
def q11EdgeS005G013082P04AtanIndex : Nat := 0
theorem q11EdgeS005G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P04AtanArgument = q11EdgeS005G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P04AtanArgument = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2328124206250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2328124206250000000 ≤ (78399425179082831 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P04AtanMagnitude = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78399425179082831 : Int) * 2328124206250000000 = (78399425179082831 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P04AtanArgument = q11EdgeS005G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P04AtanMagnitude = q11EdgeS005G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P04AtanMagnitude = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2328124206250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (78399425179082831 : Int) * 1 ≤ (1 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P04AtanReduced = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78399425179082831 : Int) * 2328124206250000000 = (78399425179082831 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P04AtanMagnitude = q11EdgeS005G013082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P04AtanIndex_exact : atIdx q11EdgeS005G013082P04AtanReduced = q11EdgeS005G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P04AtanReduced = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2328124206250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (78399425179082831 : Int) * 8 < (1 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G013082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G013082P04AtanIndex]
theorem q11EdgeS005G013082P04AtanRatio_exact : (q11EdgeS005G013082P04AtanReduced - (q11EdgeS005G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P04AtanReduced * ((q11EdgeS005G013082P04AtanIndex : Rat) / 4)) = q11EdgeS005G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P04AtanReduced = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G013082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G013082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((78399425179082831 : Int) * 1 - (0 : Int) * 2328124206250000000) * (2328124206250000000 : Int) = (78399425179082831 : Int) * 2328124206250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P04AtanReduced - ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (78399425179082831) (2328124206250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (78399425179082831 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2328124206250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P04AtanReduced * ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P04AtanReduced * ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (78399425179082831 : Int) * 1 * (2328124206250000000 : Int) = (78399425179082831 : Int) * 2328124206250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P04AtanReduced - ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P04AtanReduced * ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (78399425179082831) (2328124206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P04AtanRatio = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2328124206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (78399425179082831 : Int) * 2328124206250000000 = (78399425179082831 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P04AtanReduced - ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P04AtanReduced * ((q11EdgeS005G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P04AtanDown_exact : rdn q11EdgeS005G013082P04AtanRatio = q11EdgeS005G013082P04AtanDown := by
  have hBridge1 : q11EdgeS005G013082P04AtanRatio = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2328124206250000000 : Nat) := by decide +kernel
  have hInt3 : (37025979698 : Int) * 2328124206250000000 ≤ (78399425179082831 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (78399425179082831 : Int) * 1099511627776 < ((37025979698 : Int)+1) * 2328124206250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P04AtanRatio) = N3.frac (37025979698) 1099511627776 := root129_rdn_cert (37025979698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (37025979698 : Int) * 549755813888 = (18512989849 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P04AtanRatio) = q11EdgeS005G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P04AtanUp_exact : rup q11EdgeS005G013082P04AtanRatio = q11EdgeS005G013082P04AtanUp := by
  have hBridge1 : q11EdgeS005G013082P04AtanRatio = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2328124206250000000 : Nat) := by decide +kernel
  have hInt3 : ((37025979699 : Int)-1) * 2328124206250000000 < (78399425179082831 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (78399425179082831 : Int) * 1099511627776 ≤ (37025979699 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P04AtanRatio) = N3.frac (37025979699) 1099511627776 := root129_rup_cert (37025979699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P04AtanUp = N3.frac (37025979699) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (37025979699 : Int) * 1099511627776 = (37025979699 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P04AtanRatio) = q11EdgeS005G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P04AtanH0 : Rat := ((8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G013082P04AtanH1 : Rat := ((9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G013082P04AtanH2 : Rat := ((19116157884949692145722911619197910414757290998480282399686455208555391317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G013082P04AtanH3 : Rat := ((9035072811220406349005087079615527480176188422239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G013082P04AtanH4 : Rat := ((3321461426801887637056775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P04AtanP1 : Rat := ((342730793149177042801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G013082P04AtanP2 : Rat := ((117464396572663981375417132484851385925601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G013082P04AtanP3 : Rat := ((40258665804138599774447876978550844407351632413940549378648401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G013082P04AtanP4 : Rat := ((13797884462180073694381280995514194784724101882184534691071452026640079471507211201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G013082P04AtanP5 : Rat := ((4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G013082P04AtanP6 : Rat := ((1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G013082P04AtanH6_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 6 0 = q11EdgeS005G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P04AtanH5_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 5 1 = q11EdgeS005G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-342730793149177042801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH6)) = q11EdgeS005G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 5 0 q11EdgeS005G013082P04AtanH6 q11EdgeS005G013082P04AtanH5 q11EdgeS005G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d08b86ea765bd417 : q11EdgeS005G013082P04AtanH4 = N3.frac (3321461426801887637056775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanH4_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 4 2 = q11EdgeS005G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH4 = N3.frac (3321461426801887637056775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d08b86ea765bd417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-342730793149177042801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-342730793149177042801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH5) = N3.frac (-342730793149177042801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-342730793149177042801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321461426801887637056775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH5)) = N3.frac (3321461426801887637056775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321461426801887637056775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321461426801887637056775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH5)) = q11EdgeS005G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 4 1 q11EdgeS005G013082P04AtanH5 q11EdgeS005G013082P04AtanH4 q11EdgeS005G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_798b5af9c1a232a3 : q11EdgeS005G013082P04AtanH3 = N3.frac (9035072811220406349005087079615527480176188422239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanH3_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 3 3 = q11EdgeS005G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH3 = N3.frac (9035072811220406349005087079615527480176188422239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_798b5af9c1a232a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH4 = N3.frac (3321461426801887637056775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d08b86ea765bd417
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-342730793149177042801 : Int) * (3321461426801887637056775 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1138367109222208197173260402353386277842026775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH4) = N3.frac (-1138367109222208197173260402353386277842026775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1138367109222208197173260402353386277842026775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035072811220406349005087079615527480176188422239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH4)) = N3.frac (9035072811220406349005087079615527480176188422239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035072811220406349005087079615527480176188422239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035072811220406349005087079615527480176188422239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH4)) = q11EdgeS005G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 3 2 q11EdgeS005G013082P04AtanH4 q11EdgeS005G013082P04AtanH3 q11EdgeS005G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_adba723ac3cca161 : q11EdgeS005G013082P04AtanH2 = N3.frac (19116157884949692145722911619197910414757290998480282399686455208555391317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanH2_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 2 4 = q11EdgeS005G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH2 = N3.frac (19116157884949692145722911619197910414757290998480282399686455208555391317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adba723ac3cca161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH3 = N3.frac (9035072811220406349005087079615527480176188422239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_798b5af9c1a232a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-342730793149177042801 : Int) * (9035072811220406349005087079615527480176188422239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3096597670750134609246326206800827887436614475205826244812387963251439 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH3) = N3.frac (-3096597670750134609246326206800827887436614475205826244812387963251439) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3096597670750134609246326206800827887436614475205826244812387963251439 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116157884949692145722911619197910414757290998480282399686455208555391317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH3)) = N3.frac (19116157884949692145722911619197910414757290998480282399686455208555391317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116157884949692145722911619197910414757290998480282399686455208555391317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116157884949692145722911619197910414757290998480282399686455208555391317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH3)) = q11EdgeS005G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 2 3 q11EdgeS005G013082P04AtanH3 q11EdgeS005G013082P04AtanH2 q11EdgeS005G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6455578e95e0273c : q11EdgeS005G013082P04AtanH1 = N3.frac (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanH1_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 1 5 = q11EdgeS005G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH1 = N3.frac (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6455578e95e0273c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH2 = N3.frac (19116157884949692145722911619197910414757290998480282399686455208555391317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adba723ac3cca161
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-342730793149177042801 : Int) * (19116157884949692145722911619197910414757290998480282399686455208555391317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6551695953873702657203298916470894176096152141672921043015586858479762968127361372875412758917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH2) = N3.frac (-6551695953873702657203298916470894176096152141672921043015586858479762968127361372875412758917) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6551695953873702657203298916470894176096152141672921043015586858479762968127361372875412758917 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH2)) = N3.frac (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH2)) = q11EdgeS005G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 1 4 q11EdgeS005G013082P04AtanH2 q11EdgeS005G013082P04AtanH1 q11EdgeS005G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84a4269dd7e13983 : q11EdgeS005G013082P04AtanH0 = N3.frac (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanH0_exact : hsum (-q11EdgeS005G013082P04AtanDown ^ 2) 0 6 = q11EdgeS005G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge8 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (-342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P04AtanH0 = N3.frac (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_84a4269dd7e13983
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P04AtanH1 = N3.frac (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6455578e95e0273c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-342730793149177042801 : Int) * (9630421063767419833148461039465688060379074642084631568366488542183175640456246995176035565411963 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3300641849545549102200184077544603816296006030641940840706113172026377157423188100958991989097048548747617639648428363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH1) = N3.frac (-3300641849545549102200184077544603816296006030641940840706113172026377157423188100958991989097048548747617639648428363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3300641849545549102200184077544603816296006030641940840706113172026377157423188100958991989097048548747617639648428363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH1)) = N3.frac (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P04AtanDown ^ 2)) * q11EdgeS005G013082P04AtanH1)) = q11EdgeS005G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P04AtanDown ^ 2) 0 5 q11EdgeS005G013082P04AtanH1 q11EdgeS005G013082P04AtanH0 q11EdgeS005G013082P04AtanH1_exact hBridge33
theorem q11EdgeS005G013082P04AtanP0_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_354ca4581a6a34d9 : q11EdgeS005G013082P04AtanP1 = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP1_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP1 = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_354ca4581a6a34d9
  have hBridge2 : q11EdgeS005G013082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP0 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342730793149177042801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (342730793149177042801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP0 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 0 q11EdgeS005G013082P04AtanP0 q11EdgeS005G013082P04AtanP1 q11EdgeS005G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dca87a726fd18215 : q11EdgeS005G013082P04AtanP2 = N3.frac (117464396572663981375417132484851385925601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP2_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP2 = N3.frac (117464396572663981375417132484851385925601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dca87a726fd18215
  have hBridge2 : q11EdgeS005G013082P04AtanP1 = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_354ca4581a6a34d9
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342730793149177042801 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (117464396572663981375417132484851385925601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP1 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (117464396572663981375417132484851385925601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117464396572663981375417132484851385925601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (117464396572663981375417132484851385925601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP1 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 1 q11EdgeS005G013082P04AtanP1 q11EdgeS005G013082P04AtanP2 q11EdgeS005G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54092bc4e690eab9 : q11EdgeS005G013082P04AtanP3 = N3.frac (40258665804138599774447876978550844407351632413940549378648401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP3_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP3 = N3.frac (40258665804138599774447876978550844407351632413940549378648401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54092bc4e690eab9
  have hBridge2 : q11EdgeS005G013082P04AtanP2 = N3.frac (117464396572663981375417132484851385925601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dca87a726fd18215
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117464396572663981375417132484851385925601 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (40258665804138599774447876978550844407351632413940549378648401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP2 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (40258665804138599774447876978550844407351632413940549378648401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40258665804138599774447876978550844407351632413940549378648401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (40258665804138599774447876978550844407351632413940549378648401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP2 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 2 q11EdgeS005G013082P04AtanP2 q11EdgeS005G013082P04AtanP3 q11EdgeS005G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_631b4ba51164ee94 : q11EdgeS005G013082P04AtanP4 = N3.frac (13797884462180073694381280995514194784724101882184534691071452026640079471507211201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP4_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP4 = N3.frac (13797884462180073694381280995514194784724101882184534691071452026640079471507211201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_631b4ba51164ee94
  have hBridge2 : q11EdgeS005G013082P04AtanP3 = N3.frac (40258665804138599774447876978550844407351632413940549378648401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54092bc4e690eab9
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40258665804138599774447876978550844407351632413940549378648401 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13797884462180073694381280995514194784724101882184534691071452026640079471507211201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP3 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (13797884462180073694381280995514194784724101882184534691071452026640079471507211201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13797884462180073694381280995514194784724101882184534691071452026640079471507211201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13797884462180073694381280995514194784724101882184534691071452026640079471507211201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP3 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 3 q11EdgeS005G013082P04AtanP3 q11EdgeS005G013082P04AtanP4 q11EdgeS005G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7441881a1d34ef05 : q11EdgeS005G013082P04AtanP5 = N3.frac (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP5_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP5 = N3.frac (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7441881a1d34ef05
  have hBridge2 : q11EdgeS005G013082P04AtanP4 = N3.frac (13797884462180073694381280995514194784724101882184534691071452026640079471507211201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_631b4ba51164ee94
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13797884462180073694381280995514194784724101882184534691071452026640079471507211201 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP4 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP4 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 4 q11EdgeS005G013082P04AtanP4 q11EdgeS005G013082P04AtanP5 q11EdgeS005G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ef0a4ae42e203a2 : q11EdgeS005G013082P04AtanP6 = N3.frac (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanP6_exact : (q11EdgeS005G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P04AtanP6 = N3.frac (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ef0a4ae42e203a2
  have hBridge2 : q11EdgeS005G013082P04AtanP5 = N3.frac (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7441881a1d34ef05
  have hBridge3 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18512989849 : Int) * (18512989849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (342730793149177042801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P04AtanDown ^ 2) = (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanDown) := pow_two q11EdgeS005G013082P04AtanDown
  have hBridge10 : (q11EdgeS005G013082P04AtanDown ^ 2) = N3.frac (342730793149177042801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4728959885503682767051625799224459969605984648697736474461855763742046874379992727680285098311723614001 : Int) * (342730793149177042801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P04AtanP5 * (q11EdgeS005G013082P04AtanDown ^ 2)) = N3.frac (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P04AtanP5 * (q11EdgeS005G013082P04AtanDown ^ 2)) = q11EdgeS005G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P04AtanDown ^ 2) 5 q11EdgeS005G013082P04AtanP5 q11EdgeS005G013082P04AtanP6 q11EdgeS005G013082P04AtanP5_exact hBridge19
def q11EdgeS005G013082P04AtanSeries : QI := ⟨((635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Rat) / (45045 * 2 ^ 507)), ((635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082P04AtanShifted : QI := ⟨((635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Rat) / (45045 * 2 ^ 507)), ((635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082P04AtanPositive : QI := ⟨((635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Rat) / (45045 * 2 ^ 507)), ((635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G013082P04AtanValue : QI := ⟨((37011993379 : Rat) / 1099511627776), ((37011993381 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f22815549b212eca : q11EdgeS005G013082P04AtanSeries.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e532833740ce994 : q11EdgeS005G013082P04AtanSeries.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanSeries_exact : atser q11EdgeS005G013082P04AtanRatio = q11EdgeS005G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P04AtanRatio q11EdgeS005G013082P04AtanDown q11EdgeS005G013082P04AtanUp q11EdgeS005G013082P04AtanH0 q11EdgeS005G013082P04AtanP6 q11EdgeS005G013082P04AtanSeries
    q11EdgeS005G013082P04AtanDown_exact q11EdgeS005G013082P04AtanUp_exact q11EdgeS005G013082P04AtanH0_exact q11EdgeS005G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04AtanDown = N3.frac (18512989849) (549755813888) := by simp only [q11EdgeS005G013082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P04AtanUp = N3.frac (37025979699) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P04AtanH0 = N3.frac (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_84a4269dd7e13983
  have hBridge7 : q11EdgeS005G013082P04AtanP6 = N3.frac (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ef0a4ae42e203a2
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (18512989849 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18512989849 : Int) * (8734488252262894161012799748530303193598186974587775512243507432153504882889798237086268692694181843956530205490791087797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (161701492350352710882191333303611255691975517245347509017654828307613892106710768548836187645133888938527345691512899471365528772653 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) = N3.frac (161701492350352710882191333303611255691975517245347509017654828307613892106710768548836187645133888938527345691512899471365528772653) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18512989849 : Int) * (1620760172329318650416032925691044444807358113686024770241867257121547473409062161394829607685690622978119119198909579856801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) = N3.frac (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat)) = N3.frac (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((161701492350352710882191333303611255691975517245347509017654828307613892106710768548836187645133888938527345691512899471365528772653 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) - ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat))) = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((161701492350352710882191333303611255691975517245347509017654828307613892106710768548836187645133888938527345691512899471365528772653 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30005116617996166860238397180168077116926461519177164544650245805896681334393565218512480208169842885748405402842234063757811786613049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635326604810816232490045216670460336231579545391804812616047890119350126083166564792649496230181081827791353567936476307176938231663813642068473022445980801 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) + ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat))) = N3.frac (635326604810816232490045216670460336231579545391804812616047890119350126083166564792649496230181081827791353567936476307176938231663813642068473022445980801) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((37025979699 : Int) * 549755813888 - (18512989849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082P04AtanUp - q11EdgeS005G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((635326604810816232490045216670460336231579545391804812616047890119350126083166564792649496230181081827791353567936476307176938231663813642068473022445980801 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) + ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P04AtanUp - q11EdgeS005G013082P04AtanDown)) = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082P04AtanSeries.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f22815549b212eca
  have hBridge52 : q11EdgeS005G013082P04AtanSeries.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e532833740ce994
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) - ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat))) = q11EdgeS005G013082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanH0) + ((q11EdgeS005G013082P04AtanDown * q11EdgeS005G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P04AtanUp - q11EdgeS005G013082P04AtanDown)) = q11EdgeS005G013082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1041ebaebb3a903 : q11EdgeS005G013082P04AtanShifted.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87bb843bd8fff643 : q11EdgeS005G013082P04AtanShifted.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanShifted_exact : atanS q11EdgeS005G013082P04AtanReduced = q11EdgeS005G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P04AtanReduced q11EdgeS005G013082P04AtanRatio q11EdgeS005G013082P04AtanIndex q11EdgeS005G013082P04AtanSeries q11EdgeS005G013082P04AtanShifted
    q11EdgeS005G013082P04AtanIndex_exact q11EdgeS005G013082P04AtanRatio_exact q11EdgeS005G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04AtanSeries.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f22815549b212eca
  have hBridge5 : q11EdgeS005G013082P04AtanSeries.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e532833740ce994
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G013082P04AtanSeries.lo) = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G013082P04AtanSeries.hi) = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G013082P04AtanShifted.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1041ebaebb3a903
  have hBridge17 : q11EdgeS005G013082P04AtanShifted.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87bb843bd8fff643
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G013082P04AtanSeries.lo) = q11EdgeS005G013082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G013082P04AtanSeries.hi) = q11EdgeS005G013082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G013082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_24ed00b49a99b8f0 : q11EdgeS005G013082P04AtanPositive.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b05e8ce642e6f6a3 : q11EdgeS005G013082P04AtanPositive.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P04AtanPositive_exact : atanP q11EdgeS005G013082P04AtanMagnitude = q11EdgeS005G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P04AtanMagnitude q11EdgeS005G013082P04AtanReduced q11EdgeS005G013082P04AtanShifted q11EdgeS005G013082P04AtanPositive
    q11EdgeS005G013082P04AtanReduced_exact q11EdgeS005G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04AtanMagnitude = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2328124206250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (78399425179082831 : Int) * 1 ≤ (1 : Int) * 2328124206250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P04AtanShifted.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1041ebaebb3a903
  have hBridge10 : q11EdgeS005G013082P04AtanShifted.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87bb843bd8fff643
  have hBridge11 : q11EdgeS005G013082P04AtanPositive.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24ed00b49a99b8f0
  have hBridge12 : q11EdgeS005G013082P04AtanPositive.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b05e8ce642e6f6a3
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P04AtanShifted.lo = q11EdgeS005G013082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P04AtanShifted.hi = q11EdgeS005G013082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P04AtanValue_exact : atanI q11EdgeS005G013082P04AtanArgument = q11EdgeS005G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P04AtanArgument q11EdgeS005G013082P04AtanMagnitude q11EdgeS005G013082P04AtanPositive q11EdgeS005G013082P04AtanValue
    q11EdgeS005G013082P04AtanMagnitude_exact q11EdgeS005G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04AtanArgument = N3.frac (78399425179082831) (2328124206250000000) := by simp only [q11EdgeS005G013082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2328124206250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2328124206250000000 ≤ (78399425179082831 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P04AtanPositive.lo = N3.frac (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24ed00b49a99b8f0
  have hBridge10 : q11EdgeS005G013082P04AtanPositive.hi = N3.frac (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b05e8ce642e6f6a3
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (37011993379 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10186692276333751329977816242228012092769228523624365288078982250389141516281698834106401597571212225898580737169381650880285653223238829347015570292228489216 rfl
  have hInt13 : (635326604810816232282109758507746899890127452933240038195747511791452375788740361357785494582833674863499865725319465108940488789967131580226837341217551231 : Int) * 1099511627776 < ((37011993379 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8686892355049507618469432384152685995115397519768895952532199788124822881676517527457361769957792927235715670705939104141818835878765334504143920941492076543 rfl
  have hBridge14 : (rdn q11EdgeS005G013082P04AtanPositive.lo) = N3.frac (37011993379) 1099511627776 := root129_rdn_cert (37011993379 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((37011993381 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10186692504961205406811212903044556415407037479223081042254470748702079714856739674566494541452064730275325223490360397054930954297075573544848814091100225535 rfl
  have hInt17 : (635326604827981657715751255496459365432755470226087723179566399090352411879837081147036256771968092132050996614920656496674467690687916921423153297302162561 : Int) * 1099511627776 ≤ (37011993381 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8686892126422053541636035723336141672477588564170180198356711289811884683101476686997268826076940422858971184384960357967173534804928590306310677142620340224 rfl
  have hBridge18 : (rup q11EdgeS005G013082P04AtanPositive.hi) = N3.frac (37011993381) 1099511627776 := root129_rup_cert (37011993381 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082P04AtanValue.lo = N3.frac (37011993379) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082P04AtanValue.hi = N3.frac (37011993381) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (37011993379 : Int) * 1099511627776 = (37011993379 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082P04AtanPositive.lo) = q11EdgeS005G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (37011993381 : Int) * 1099511627776 = (37011993381 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082P04AtanPositive.hi) = q11EdgeS005G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082P04 : EV := ⟨⟨((1008168927 : Rat) / 274877906944), ((4032675711 : Rat) / 1099511627776)⟩, ⟨((108934123445 : Rat) / 1099511627776), ((54467061723 : Rat) / 549755813888)⟩, ⟨((37011993379 : Rat) / 1099511627776), ((37011993381 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P04AtU_exact : edge q11EdgeS005G013082P04U q11EdgeS005G013082Y = q11EdgeS005G013082P04 := by
  refine q11Edge082_exact q11EdgeS005G013082P04U q11EdgeS005G013082Y q11EdgeS005G013082P04LogArgument q11EdgeS005G013082P04AtanArgument q11EdgeS005G013082P04LogValue q11EdgeS005G013082P04AtanValue q11EdgeS005G013082P04
    q11EdgeS005G013082P04LogArgument_exact q11EdgeS005G013082P04AtanArgument_exact q11EdgeS005G013082P04LogValue_exact q11EdgeS005G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P04U = N3.frac (7918341943087365931) (213081574157867845000) := by simp only [q11EdgeS005G013082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (7918341943087365931 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P04LogValue.lo = N3.frac (108934123445) (549755813888) := by simp only [q11EdgeS005G013082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P04LogValue.hi = N3.frac (54467061723) (274877906944) := by simp only [q11EdgeS005G013082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (108934123445 : Int) * (1099511627776 : Int) = (108934123445 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) = N3.frac (108934123445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (54467061723 : Int) * (549755813888 : Int) = (54467061723 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) = N3.frac (54467061723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P04AtanValue.lo = N3.frac (37011993379) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P04AtanValue.hi = N3.frac (37011993381) (1099511627776) := by simp only [q11EdgeS005G013082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((108934123445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-990577504331 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-990577504331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7918341943087365931 : Int) * (-990577504331 : Int) * (234285668451389730653439262720000 : Int) = (-7843731400422964181026534347161 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-7843731400422964181026534347161) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (37011993379 : Int) * (2928570855642371633167990784 : Int) = (108787753605358470903671875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.lo) = N3.frac (108787753605358470903671875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-7843731400422964181026534347161 : Int) * 2928570855642371633167990784 + (108787753605358470903671875 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (859288888005713491267215652839 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.lo)) = N3.frac (859288888005713491267215652839) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((54467061723 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-495288752165 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-495288752165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7918341943087365931 : Int) * (-495288752165 : Int) * (23428566845138973065343926272000 : Int) = (-784373140041504583908344698123 : Int) * 213081574157867845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-784373140041504583908344698123) (23428566845138973065343926272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (37011993381 : Int) * (2928570855642371633167990784 : Int) = (108787753611236984524453125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.hi) = N3.frac (108787753611236984524453125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-784373140041504583908344698123 : Int) * 2928570855642371633167990784 + (108787753611236984524453125 : Int) * 23428566845138973065343926272000) * (23428566845138973065343926272000 : Int) = (85928888848391292287280301877 : Int) * 23428566845138973065343926272000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.hi)) = N3.frac (85928888848391292287280301877) (23428566845138973065343926272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (4032675708 : Int) * 234285668451389730653439262720000 ≤ (859288888005713491267215652839 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (859288888005713491267215652839 : Int) * 1099511627776 < ((4032675708 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.lo))) = N3.frac (4032675708) 1099511627776 := root129_rdn_cert (4032675708 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23428566845138973065343926272000 : Nat) := by decide +kernel
  have hInt83 : ((4032675711 : Int)-1) * 23428566845138973065343926272000 < (85928888848391292287280301877 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (85928888848391292287280301877 : Int) * 1099511627776 ≤ (4032675711 : Int) * 23428566845138973065343926272000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.hi))) = N3.frac (4032675711) 1099511627776 := root129_rup_cert (4032675711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P04.g.lo = N3.frac (1008168927) (274877906944) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4032675708 : Int) * 274877906944 = (1008168927 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.lo))) = q11EdgeS005G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P04.g.hi = N3.frac (4032675711) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4032675711 : Int) * 1099511627776 = (4032675711 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P04AtanValue.hi))) = q11EdgeS005G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P04.l.lo = N3.frac (108934123445) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (108934123445 : Int) * 1099511627776 = (108934123445 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.lo) = q11EdgeS005G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P04.l.hi = N3.frac (54467061723) (549755813888) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (54467061723 : Int) * 549755813888 = (54467061723 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P04LogValue.hi) = q11EdgeS005G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P04.a.lo = N3.frac (37011993379) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (37011993379 : Int) * 1099511627776 = (37011993379 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P04AtanValue.lo = q11EdgeS005G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P04.a.hi = N3.frac (37011993381) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (37011993381 : Int) * 1099511627776 = (37011993381 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P04AtanValue.hi = q11EdgeS005G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P04_exact : edge (q11EdgeS005G013082X - pinnedEdge 4) q11EdgeS005G013082Y = q11EdgeS005G013082P04 := by
  rw [q11EdgeS005G013082P04U_exact]
  exact q11EdgeS005G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
