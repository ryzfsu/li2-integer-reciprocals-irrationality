/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G008.Coordinates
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

def q11EdgeS005G008082P05U : Rat := ((284134186672716950533 : Rat) / 1281448315769882022500)
def q11EdgeS005G008082P05LogArgument : Rat := ((2232282618991690309118896787810418768984089 : Rat) / 1642109785989467266555552503568690506250000)
def q11EdgeS005G008082P05AtanArgument : Rat := ((9165618924926353243 : Rat) / 47316658412500000000)
theorem q11EdgeS005G008082P05U_exact : q11EdgeS005G008082X - pinnedEdge 5 = q11EdgeS005G008082P05U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (28 : Int) * 2562896631539764045000) * (1281448315769882022500 : Int) = (284134186672716950533 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 5) = N3.frac (284134186672716950533) (1281448315769882022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P05U = N3.frac (284134186672716950533) (1281448315769882022500) := by simp only [q11EdgeS005G008082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (284134186672716950533 : Int) * 1281448315769882022500 = (284134186672716950533 : Int) * 1281448315769882022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 5) = q11EdgeS005G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P05LogArgument_exact : q11EdgeS005G008082P05U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P05LogArgument := by
  have hBridge1 : q11EdgeS005G008082P05U = N3.frac (284134186672716950533) (1281448315769882022500) := by simp only [q11EdgeS005G008082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (284134186672716950533 : Int) * (284134186672716950533 : Int) * (1642109785989467266555552503568690506250000 : Int) = (80732236036166362748740537810418768984089 : Int) * 1281448315769882022500 * 1281448315769882022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05U * q11EdgeS005G008082P05U) = N3.frac (80732236036166362748740537810418768984089) (1642109785989467266555552503568690506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05U ^ 2) = (q11EdgeS005G008082P05U * q11EdgeS005G008082P05U) := pow_two q11EdgeS005G008082P05U
  have hBridge8 : (q11EdgeS005G008082P05U ^ 2) = N3.frac (80732236036166362748740537810418768984089) (1642109785989467266555552503568690506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((80732236036166362748740537810418768984089 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 1642109785989467266555552503568690506250000) * (1642109785989467266555552503568690506250000 : Int) = (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P05U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P05LogArgument = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 = (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P05U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P05AtanArgument_exact : q11EdgeS005G008082P05U / q11EdgeS005G008082Y = q11EdgeS005G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P05U = N3.frac (284134186672716950533) (1281448315769882022500) := by simp only [q11EdgeS005G008082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (284134186672716950533 : Int) * 512579326307952809 * (47316658412500000000 : Int) = (9165618924926353243 : Int) * 1281448315769882022500 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05U / q11EdgeS005G008082Y) = N3.frac (9165618924926353243) (47316658412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P05AtanArgument = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9165618924926353243 : Int) * 47316658412500000000 = (9165618924926353243 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P05U / q11EdgeS005G008082Y) = q11EdgeS005G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P05LogK : Int := 1
def q11EdgeS005G008082P05LogDown : Rat := ((186834394159 : Rat) / 274877906944)
def q11EdgeS005G008082P05LogUp : Rat := ((747337576637 : Rat) / 1099511627776)
def q11EdgeS005G008082P05LogY : Rat := ((-88043512785 : Rat) / 461712301103)
theorem q11EdgeS005G008082P05LogK_exact : logRed q11EdgeS005G008082P05LogArgument = q11EdgeS005G008082P05LogK := by
  have hBridge1 : q11EdgeS005G008082P05LogArgument = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1642109785989467266555552503568690506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-755265275145520457615937996131654463301191 : Int) * 2232282618991690309118896787810418768984089 + (1026706960046175635549753248879574651691967 : Int) * 1642109785989467266555552503568690506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P05LogArgument.num = (2232282618991690309118896787810418768984089 : Int) ∧ q11EdgeS005G008082P05LogArgument.den = (1642109785989467266555552503568690506250000 : Nat) := N3.canonical hInt2 (-755265275145520457615937996131654463301191) (1026706960046175635549753248879574651691967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2232282618991690309118896787810418768984089 := by decide +kernel
  have hInt6 : (2232282618991690309118896787810418768984089 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2232282618991690309118896787810418768984089 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1642109785989467266555552503568690506250000 := by decide +kernel
  have hInt9 : (1642109785989467266555552503568690506250000 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1642109785989467266555552503568690506250000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2232282618991690309118896787810418768984089 : Int) * 1 * (1642109785989467266555552503568690506250000 : Int) = (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P05LogArgument / pow2z (0 : Int)) = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1642109785989467266555552503568690506250000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1642109785989467266555552503568690506250000 < (2232282618991690309118896787810418768984089 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G008082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2232282618991690309118896787810418768984089 : Int) - (Nat.log2 1642109785989467266555552503568690506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G008082P05LogArgument (0) he hBridge42
theorem q11EdgeS005G008082P05LogDown_exact : rdn (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK) = q11EdgeS005G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogArgument = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3284219571978934533111105007137381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2232282618991690309118896787810418768984089 : Int) * 1 * (3284219571978934533111105007137381012500000 : Int) = (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK) = N3.frac (2232282618991690309118896787810418768984089) (3284219571978934533111105007137381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3284219571978934533111105007137381012500000 : Nat) := by decide +kernel
  have hInt17 : (747337576636 : Int) * 3284219571978934533111105007137381012500000 ≤ (2232282618991690309118896787810418768984089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2232282618991690309118896787810418768984089 : Int) * 1099511627776 < ((747337576636 : Int)+1) * 3284219571978934533111105007137381012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK)) = N3.frac (747337576636) 1099511627776 := root129_rdn_cert (747337576636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P05LogDown = N3.frac (186834394159) (274877906944) := by simp only [q11EdgeS005G008082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (747337576636 : Int) * 274877906944 = (186834394159 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK)) = q11EdgeS005G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P05LogUp_exact : rup (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK) = q11EdgeS005G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogArgument = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3284219571978934533111105007137381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2232282618991690309118896787810418768984089 : Int) * 1 * (3284219571978934533111105007137381012500000 : Int) = (2232282618991690309118896787810418768984089 : Int) * 1642109785989467266555552503568690506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK) = N3.frac (2232282618991690309118896787810418768984089) (3284219571978934533111105007137381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3284219571978934533111105007137381012500000 : Nat) := by decide +kernel
  have hInt17 : ((747337576637 : Int)-1) * 3284219571978934533111105007137381012500000 < (2232282618991690309118896787810418768984089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2232282618991690309118896787810418768984089 : Int) * 1099511627776 ≤ (747337576637 : Int) * 3284219571978934533111105007137381012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK)) = N3.frac (747337576637) 1099511627776 := root129_rup_cert (747337576637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P05LogUp = N3.frac (747337576637) (1099511627776) := by simp only [q11EdgeS005G008082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (747337576637 : Int) * 1099511627776 = (747337576637 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P05LogArgument / pow2z q11EdgeS005G008082P05LogK)) = q11EdgeS005G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P05LogY_exact : logCoordinate q11EdgeS005G008082P05LogDown = q11EdgeS005G008082P05LogY := by
  have hBridge1 : q11EdgeS005G008082P05LogDown = N3.frac (186834394159) (274877906944) := by simp only [q11EdgeS005G008082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((186834394159 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88043512785 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P05LogDown - (1 : Rat)) = N3.frac (-88043512785) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((186834394159 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461712301103 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P05LogDown + (1 : Rat)) = N3.frac (461712301103) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-88043512785 : Int) * 274877906944 * (461712301103 : Int) = (-88043512785 : Int) * 274877906944 * (461712301103 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P05LogDown - (1 : Rat)) / (q11EdgeS005G008082P05LogDown + (1 : Rat))) = N3.frac (-88043512785) (461712301103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P05LogDown = ((q11EdgeS005G008082P05LogDown - (1 : Rat)) / (q11EdgeS005G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P05LogDown = N3.frac (-88043512785) (461712301103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-88043512785 : Int) * 461712301103 = (-88043512785 : Int) * 461712301103 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P05LogDown = q11EdgeS005G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P05LogH0 : Rat := ((34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548 : Rat) / 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773)
def q11EdgeS005G008082P05LogH1 : Rat := ((162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277 : Rat) / 477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191)
def q11EdgeS005G008082P05LogH2 : Rat := ((765905955509121201195445254565154506782681591585435633110212490885568608 : Rat) / 3729833123816298912034880664043800000067540303674035859169479485884493665)
def q11EdgeS005G008082P05LogH3 : Rat := ((514453172009182517077987492966650345358090086391 : Rat) / 3499262369862399077049240450487265824901551133837)
def q11EdgeS005G008082P05LogH4 : Rat := ((2414725680179802811288724 : Rat) / 21104646649992906166644291)
def q11EdgeS005G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P05LogP1 : Rat := ((7751660143522458456225 : Rat) / 213178248989827335016609)
def q11EdgeS005G008082P05LogP2 : Rat := ((60088234980674621232258248318831010241250625 : Rat) / 45444965842368819182457668188146309414305858881)
def q11EdgeS005G008082P05LogP3 : Rat := ((465783576194307443143006114694121350026706435493640341350816390625 : Rat) / 9687878243678698472817871854659220779396208580971521712128518145154529)
def q11EdgeS005G008082P05LogP4 : Rat := ((3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625 : Rat) / 2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161)
def q11EdgeS005G008082P05LogP5 : Rat := ((27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625 : Rat) / 440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049)
def q11EdgeS005G008082P05LogP6 : Rat := ((216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625 : Rat) / 93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841)
theorem q11EdgeS005G008082P05LogH6_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 6 0 = q11EdgeS005G008082P05LogH6 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P05LogH5_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 5 1 = q11EdgeS005G008082P05LogH5 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213178248989827335016609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH6)) = q11EdgeS005G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 5 0 q11EdgeS005G008082P05LogH6 q11EdgeS005G008082P05LogH5 q11EdgeS005G008082P05LogH6_exact hBridge32
theorem q11EdgeS005G008082P05LogH4_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 4 2 = q11EdgeS005G008082P05LogH4 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH4 = N3.frac (2414725680179802811288724) (21104646649992906166644291) := by simp only [q11EdgeS005G008082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2344960738888100685182699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (1 : Int) * (2344960738888100685182699 : Int) = (7751660143522458456225 : Int) * 213178248989827335016609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH5) = N3.frac (7751660143522458456225) (2344960738888100685182699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2344960738888100685182699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21104646649992906166644291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2344960738888100685182699 + (7751660143522458456225 : Int) * 9) * (21104646649992906166644291 : Int) = (2414725680179802811288724 : Int) * 9 * 2344960738888100685182699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH5)) = N3.frac (2414725680179802811288724) (21104646649992906166644291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21104646649992906166644291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21104646649992906166644291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2414725680179802811288724 : Int) * 21104646649992906166644291 = (2414725680179802811288724 : Int) * 21104646649992906166644291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH5)) = q11EdgeS005G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 4 1 q11EdgeS005G008082P05LogH5 q11EdgeS005G008082P05LogH4 q11EdgeS005G008082P05LogH5_exact hBridge32
theorem q11EdgeS005G008082P05LogH3_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 3 3 = q11EdgeS005G008082P05LogH3 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH3 = N3.frac (514453172009182517077987492966650345358090086391) (3499262369862399077049240450487265824901551133837) := by simp only [q11EdgeS005G008082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH4 = N3.frac (2414725680179802811288724) (21104646649992906166644291) := by simp only [q11EdgeS005G008082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21104646649992906166644291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (499894624266057011007034350069609403557364447691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (2414725680179802811288724 : Int) * (499894624266057011007034350069609403557364447691 : Int) = (2079792534732215152993306128148705971532234100 : Int) * 213178248989827335016609 * 21104646649992906166644291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH4) = N3.frac (2079792534732215152993306128148705971532234100) (499894624266057011007034350069609403557364447691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (499894624266057011007034350069609403557364447691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3499262369862399077049240450487265824901551133837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 499894624266057011007034350069609403557364447691 + (2079792534732215152993306128148705971532234100 : Int) * 7) * (3499262369862399077049240450487265824901551133837 : Int) = (514453172009182517077987492966650345358090086391 : Int) * 7 * 499894624266057011007034350069609403557364447691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH4)) = N3.frac (514453172009182517077987492966650345358090086391) (3499262369862399077049240450487265824901551133837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3499262369862399077049240450487265824901551133837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3499262369862399077049240450487265824901551133837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (514453172009182517077987492966650345358090086391 : Int) * 3499262369862399077049240450487265824901551133837 = (514453172009182517077987492966650345358090086391 : Int) * 3499262369862399077049240450487265824901551133837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH4)) = q11EdgeS005G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 3 2 q11EdgeS005G008082P05LogH4 q11EdgeS005G008082P05LogH3 q11EdgeS005G008082P05LogH4_exact hBridge32
theorem q11EdgeS005G008082P05LogH2_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 2 4 = q11EdgeS005G008082P05LogH2 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH2 = N3.frac (765905955509121201195445254565154506782681591585435633110212490885568608) (3729833123816298912034880664043800000067540303674035859169479485884493665) := by simp only [q11EdgeS005G008082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH3 = N3.frac (514453172009182517077987492966650345358090086391) (3499262369862399077049240450487265824901551133837) := by simp only [q11EdgeS005G008082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3499262369862399077049240450487265824901551133837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (745966624763259782406976132808760000013508060734807171833895897176898733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (514453172009182517077987492966650345358090086391 : Int) * (745966624763259782406976132808760000013508060734807171833895897176898733 : Int) = (3987866149172283757693824351278901353834706170125692255263318741733975 : Int) * 213178248989827335016609 * 3499262369862399077049240450487265824901551133837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH3) = N3.frac (3987866149172283757693824351278901353834706170125692255263318741733975) (745966624763259782406976132808760000013508060734807171833895897176898733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (745966624763259782406976132808760000013508060734807171833895897176898733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3729833123816298912034880664043800000067540303674035859169479485884493665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 745966624763259782406976132808760000013508060734807171833895897176898733 + (3987866149172283757693824351278901353834706170125692255263318741733975 : Int) * 5) * (3729833123816298912034880664043800000067540303674035859169479485884493665 : Int) = (765905955509121201195445254565154506782681591585435633110212490885568608 : Int) * 5 * 745966624763259782406976132808760000013508060734807171833895897176898733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH3)) = N3.frac (765905955509121201195445254565154506782681591585435633110212490885568608) (3729833123816298912034880664043800000067540303674035859169479485884493665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3729833123816298912034880664043800000067540303674035859169479485884493665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3729833123816298912034880664043800000067540303674035859169479485884493665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (765905955509121201195445254565154506782681591585435633110212490885568608 : Int) * 3729833123816298912034880664043800000067540303674035859169479485884493665 = (765905955509121201195445254565154506782681591585435633110212490885568608 : Int) * 3729833123816298912034880664043800000067540303674035859169479485884493665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH3)) = q11EdgeS005G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 2 3 q11EdgeS005G008082P05LogH3 q11EdgeS005G008082P05LogH2 q11EdgeS005G008082P05LogH3_exact hBridge32
theorem q11EdgeS005G008082P05LogH1_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 1 5 = q11EdgeS005G008082P05LogH1 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH1 = N3.frac (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277) (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191) := by simp only [q11EdgeS005G008082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH2 = N3.frac (765905955509121201195445254565154506782681591585435633110212490885568608) (3729833123816298912034880664043800000067540303674035859169479485884493665) := by simp only [q11EdgeS005G008082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3729833123816298912034880664043800000067540303674035859169479485884493665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (765905955509121201195445254565154506782681591585435633110212490885568608 : Int) * (159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397 : Int) = (1187408533801308026278369185926837387813149762688981338475571588585456013159075400413400436960 : Int) * 213178248989827335016609 * 3729833123816298912034880664043800000067540303674035859169479485884493665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH2) = N3.frac (1187408533801308026278369185926837387813149762688981338475571588585456013159075400413400436960) (159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397 + (1187408533801308026278369185926837387813149762688981338475571588585456013159075400413400436960 : Int) * 3) * (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 : Int) = (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277 : Int) * 3 * 159023858871883291383132590973256828528058066779115128107761554390536068861392657406477666056397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH2)) = N3.frac (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277) (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277 : Int) * 477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 = (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277 : Int) * 477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH2)) = q11EdgeS005G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 1 4 q11EdgeS005G008082P05LogH2 q11EdgeS005G008082P05LogH1 q11EdgeS005G008082P05LogH2_exact hBridge32
theorem q11EdgeS005G008082P05LogH0_exact : hsum (q11EdgeS005G008082P05LogY ^ 2) 0 6 = q11EdgeS005G008082P05LogH0 := by
  have hBridge1 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge8 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P05LogH0 = N3.frac (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548) (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773) := by simp only [q11EdgeS005G008082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P05LogH1 = N3.frac (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277) (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191) := by simp only [q11EdgeS005G008082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7751660143522458456225 : Int) * (162586084473287215461967698531037340691497516067182072123188269156292436900869883607717867367277 : Int) * (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) = (420104023634318710328523140632590132086111774515662181676450656963821957301747282872955780803055057940222615500649775 : Int) * 213178248989827335016609 * 477071576615649874149397772919770485584174200337345384323284663171608206584177972219432998169191 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH1) = N3.frac (420104023634318710328523140632590132086111774515662181676450656963821957301747282872955780803055057940222615500649775) (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 + (420104023634318710328523140632590132086111774515662181676450656963821957301747282872955780803055057940222615500649775 : Int) * 1) * (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) = (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548 : Int) * 1 * 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH1)) = N3.frac (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548) (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548 : Int) * 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 = (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548 : Int) * 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P05LogY ^ 2) * q11EdgeS005G008082P05LogH1)) = q11EdgeS005G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 0 5 q11EdgeS005G008082P05LogH1 q11EdgeS005G008082P05LogH0 q11EdgeS005G008082P05LogH1_exact hBridge32
theorem q11EdgeS005G008082P05LogP0_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P05LogP0 := by
  have hBridge1 : q11EdgeS005G008082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P05LogP1_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P05LogP1 := by
  have hBridge1 : q11EdgeS005G008082P05LogP1 = N3.frac (7751660143522458456225) (213178248989827335016609) := by simp only [q11EdgeS005G008082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7751660143522458456225 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 1 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP0 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7751660143522458456225 : Int) * 213178248989827335016609 = (7751660143522458456225 : Int) * 213178248989827335016609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP0 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 0 q11EdgeS005G008082P05LogP0 q11EdgeS005G008082P05LogP1 q11EdgeS005G008082P05LogP0_exact hBridge19
theorem q11EdgeS005G008082P05LogP2_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P05LogP2 := by
  have hBridge1 : q11EdgeS005G008082P05LogP2 = N3.frac (60088234980674621232258248318831010241250625) (45444965842368819182457668188146309414305858881) := by simp only [q11EdgeS005G008082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP1 = N3.frac (7751660143522458456225) (213178248989827335016609) := by simp only [q11EdgeS005G008082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45444965842368819182457668188146309414305858881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7751660143522458456225 : Int) * (7751660143522458456225 : Int) * (45444965842368819182457668188146309414305858881 : Int) = (60088234980674621232258248318831010241250625 : Int) * 213178248989827335016609 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP1 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (60088234980674621232258248318831010241250625) (45444965842368819182457668188146309414305858881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45444965842368819182457668188146309414305858881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45444965842368819182457668188146309414305858881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60088234980674621232258248318831010241250625 : Int) * 45444965842368819182457668188146309414305858881 = (60088234980674621232258248318831010241250625 : Int) * 45444965842368819182457668188146309414305858881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP1 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 1 q11EdgeS005G008082P05LogP1 q11EdgeS005G008082P05LogP2 q11EdgeS005G008082P05LogP1_exact hBridge19
theorem q11EdgeS005G008082P05LogP3_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P05LogP3 := by
  have hBridge1 : q11EdgeS005G008082P05LogP3 = N3.frac (465783576194307443143006114694121350026706435493640341350816390625) (9687878243678698472817871854659220779396208580971521712128518145154529) := by simp only [q11EdgeS005G008082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP2 = N3.frac (60088234980674621232258248318831010241250625) (45444965842368819182457668188146309414305858881) := by simp only [q11EdgeS005G008082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (45444965842368819182457668188146309414305858881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9687878243678698472817871854659220779396208580971521712128518145154529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60088234980674621232258248318831010241250625 : Int) * (7751660143522458456225 : Int) * (9687878243678698472817871854659220779396208580971521712128518145154529 : Int) = (465783576194307443143006114694121350026706435493640341350816390625 : Int) * 45444965842368819182457668188146309414305858881 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP2 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (465783576194307443143006114694121350026706435493640341350816390625) (9687878243678698472817871854659220779396208580971521712128518145154529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9687878243678698472817871854659220779396208580971521712128518145154529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9687878243678698472817871854659220779396208580971521712128518145154529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (465783576194307443143006114694121350026706435493640341350816390625 : Int) * 9687878243678698472817871854659220779396208580971521712128518145154529 = (465783576194307443143006114694121350026706435493640341350816390625 : Int) * 9687878243678698472817871854659220779396208580971521712128518145154529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP2 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 2 q11EdgeS005G008082P05LogP2 q11EdgeS005G008082P05LogP3 q11EdgeS005G008082P05LogP2_exact hBridge19
theorem q11EdgeS005G008082P05LogP4_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P05LogP4 := by
  have hBridge1 : q11EdgeS005G008082P05LogP4 = N3.frac (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625) (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161) := by simp only [q11EdgeS005G008082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP3 = N3.frac (465783576194307443143006114694121350026706435493640341350816390625) (9687878243678698472817871854659220779396208580971521712128518145154529) := by simp only [q11EdgeS005G008082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (9687878243678698472817871854659220779396208580971521712128518145154529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (465783576194307443143006114694121350026706435493640341350816390625 : Int) * (7751660143522458456225 : Int) * (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 : Int) = (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625 : Int) * 9687878243678698472817871854659220779396208580971521712128518145154529 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP3 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625) (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625 : Int) * 2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 = (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625 : Int) * 2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP3 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 3 q11EdgeS005G008082P05LogP3 q11EdgeS005G008082P05LogP4 q11EdgeS005G008082P05LogP3_exact hBridge19
theorem q11EdgeS005G008082P05LogP5_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P05LogP5 := by
  have hBridge1 : q11EdgeS005G008082P05LogP5 = N3.frac (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625) (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049) := by simp only [q11EdgeS005G008082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP4 = N3.frac (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625) (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161) := by simp only [q11EdgeS005G008082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3610595983092769198653316675857229041996198190195418270835318074266460921964364062890625 : Int) * (7751660143522458456225 : Int) * (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 : Int) = (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625 : Int) * 2065244920414068719261462220431906864000754114014482183217682524552416478719385161123086572161 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP4 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625) (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625 : Int) * 440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 = (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625 : Int) * 440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP4 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 4 q11EdgeS005G008082P05LogP4 q11EdgeS005G008082P05LogP5 q11EdgeS005G008082P05LogP4_exact hBridge19
theorem q11EdgeS005G008082P05LogP6_exact : (q11EdgeS005G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P05LogP6 := by
  have hBridge1 : q11EdgeS005G008082P05LogP6 = N3.frac (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625) (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841) := by simp only [q11EdgeS005G008082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P05LogP5 = N3.frac (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625) (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049) := by simp only [q11EdgeS005G008082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge10 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge9.trans hBridge8
  have hInt11 : (440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27988112976502507272077798547488374902708419282254126590016751593867618312746289245234595023621079748525390625 : Int) * (7751660143522458456225 : Int) * (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 : Int) = (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625 : Int) * 440265295869006479853808759846457293778365578885626982214990139103308081834580772276601619973668210765501165812022049 * 213178248989827335016609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P05LogP5 * (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625) (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625 : Int) * 93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 = (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625 : Int) * 93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P05LogP5 * (q11EdgeS005G008082P05LogY ^ 2)) = q11EdgeS005G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05LogY ^ 2) 5 q11EdgeS005G008082P05LogP5 q11EdgeS005G008082P05LogP6 q11EdgeS005G008082P05LogP5_exact hBridge19
def q11EdgeS005G008082P05LogPositive : QI := ⟨((337597114681 : Rat) / 1099511627776), ((337597116695 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P05LogPositive_exact : logPos q11EdgeS005G008082P05LogArgument q11EdgeS005G008082P05LogK = q11EdgeS005G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P05LogArgument q11EdgeS005G008082P05LogK q11EdgeS005G008082P05LogDown q11EdgeS005G008082P05LogUp q11EdgeS005G008082P05LogY q11EdgeS005G008082P05LogH0 q11EdgeS005G008082P05LogP6 q11EdgeS005G008082P05LogPositive
    q11EdgeS005G008082P05LogDown_exact q11EdgeS005G008082P05LogUp_exact q11EdgeS005G008082P05LogY_exact q11EdgeS005G008082P05LogH0_exact q11EdgeS005G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05LogDown = N3.frac (186834394159) (274877906944) := by simp only [q11EdgeS005G008082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P05LogUp = N3.frac (747337576637) (1099511627776) := by simp only [q11EdgeS005G008082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P05LogY = N3.frac (-88043512785) (461712301103) := by simp only [q11EdgeS005G008082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P05LogH0 = N3.frac (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548) (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773) := by simp only [q11EdgeS005G008082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P05LogP6 = N3.frac (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625) (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841) := by simp only [q11EdgeS005G008082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (186834394159 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461712301103 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-88043512785 : Int) * 1 < (0 : Int) * 461712301103 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P05LogY) = N3.frac (88043512785) (461712301103) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88043512785) (461712301103))
  have hInt18 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-88043512785 : Int) * (34320531805547817659071797648809801753020261348708939812230691367918544258564466748171280518775507286883812383026347548 : Int) * (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) = (-3021700180809748417995336587525918720675354792419096885601928374820725490267508973889325511724632808357615598354521547334191401180 : Int) * 461712301103 * 33900427781913498948743274508177211620934149574193277630554240710954722301262719465298324737972452228943589767525697773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0) = N3.frac (-3021700180809748417995336587525918720675354792419096885601928374820725490267508973889325511724632808357615598354521547334191401180) (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3021700180809748417995336587525918720675354792419096885601928374820725490267508973889325511724632808357615598354521547334191401180 : Int) * (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) = (-6043400361619496835990673175051837441350709584838193771203856749641450980535017947778651023449265616715231196709043094668382802360 : Int) * 1 * 15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) = N3.frac (-6043400361619496835990673175051837441350709584838193771203856749641450980535017947778651023449265616715231196709043094668382802360) (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43334001031703072090458500019088414201611713573457155288663621565316498058382294798079468215722655422067503945809654107329006423001483583191357344960623 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88043512785 : Int) * (216954339852358207458887517444960531166383680203585055594625868548871215627873703254129528448512254375272870266100546181152587890625 : Int) * (43334001031703072090458500019088414201611713573457155288663621565316498058382294798079468215722655422067503945809654107329006423001483583191357344960623 : Int) = (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 461712301103 * 93854984864343063386199806901635557876859016394585243246576056700986972877252054395064745335929411706245128912141341950901256585881289211841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) = N3.frac (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625) (43334001031703072090458500019088414201611713573457155288663621565316498058382294798079468215722655422067503945809654107329006423001483583191357344960623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (461712301103 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-88043512785 : Int) * (-88043512785 : Int) * (213178248989827335016609 : Int) = (7751660143522458456225 : Int) * 461712301103 * 461712301103 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) = N3.frac (7751660143522458456225) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P05LogY ^ 2) = (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogY) := pow_two q11EdgeS005G008082P05LogY
  have hBridge39 : (q11EdgeS005G008082P05LogY ^ 2) = N3.frac (7751660143522458456225) (213178248989827335016609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 213178248989827335016609 - (7751660143522458456225 : Int) * 1) * (213178248989827335016609 : Int) = (205426588846304876560384 : Int) * 1 * 213178248989827335016609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2)) = N3.frac (205426588846304876560384) (213178248989827335016609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43334001031703072090458500019088414201611713573457155288663621565316498058382294798079468215722655422067503945809654107329006423001483583191357344960623 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (213178248989827335016609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (41758275317430772535111530341669081007769325487621351623110334229290048062619374563171549587648440866973321301827943405417076182955461652206642998018048 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (205426588846304876560384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 213178248989827335016609 * (41758275317430772535111530341669081007769325487621351623110334229290048062619374563171549587648440866973321301827943405417076182955461652206642998018048 : Int) = (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 43334001031703072090458500019088414201611713573457155288663621565316498058382294798079468215722655422067503945809654107329006423001483583191357344960623 * (205426588846304876560384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))) = N3.frac (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625) (41758275317430772535111530341669081007769325487621351623110334229290048062619374563171549587648440866973321301827943405417076182955461652206642998018048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (41758275317430772535111530341669081007769325487621351623110334229290048062619374563171549587648440866973321301827943405417076182955461652206642998018048 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * (20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 : Int) = (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 1 * 41758275317430772535111530341669081007769325487621351623110334229290048062619374563171549587648440866973321301827943405417076182955461652206642998018048 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2)))) = N3.frac (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625) (20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((747337576637 : Int) * 274877906944 - (186834394159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (747337576636 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (186834394159 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (747337576636 : Int) = (1 : Int) * 1099511627776 * (186834394159 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) / q11EdgeS005G008082P05LogDown) = N3.frac (1) (747337576636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6043400361619496835990673175051837441350709584838193771203856749641450980535017947778651023449265616715231196709043094668382802360 : Int) * 20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 - (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619) * (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) = (-88676794590116971735770532457817614988457749176312896108390617846757893770041025608089670944352159822244502815570463429808718674559093200286243180383035 : Int) * 15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 * 20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) = N3.frac (-88676794590116971735770532457817614988457749176312896108390617846757893770041025608089670944352159822244502815570463429808718674559093200286243180383035) (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-88676794590116971735770532457817614988457749176312896108390617846757893770041025608089670944352159822244502815570463429808718674559093200286243180383035 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) * (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Int) = (33625924500064874640098226492751792632473249065013285869227020459793512532884832536504731652094458143954813463649693627998755390125108331849449339897784104628523935369 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogK : Rat) * L2.lo)) = N3.frac (33625924500064874640098226492751792632473249065013285869227020459793512532884832536504731652094458143954813463649693627998755390125108331849449339897784104628523935369) (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6043400361619496835990673175051837441350709584838193771203856749641450980535017947778651023449265616715231196709043094668382802360 : Int) * 20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 + (19101422194552334850806245504042293059567892510219692245080378434874272270451190194820249242002609882318509141137069789795790797984078369140625 : Int) * 15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619) * (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) = (-88676794169885683455619165740080213899527301865819260883557388454989568202807035658163486658306676498187085404563262324793183299051695644636519059289285 : Int) * 15652244519563351844122428723165700967607698766335165839676933979909867533760361806870439271140210441249286210345534741457552543619 * 20879137658715386267555765170834540503884662743810675811555167114645024031309687281585774793824220433486660650913971702708538091477730826103321499009024 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) = N3.frac (-88676794169885683455619165740080213899527301865819260883557388454989568202807035658163486658306676498187085404563262324793183299051695644636519059289285) (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (747337576636 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-88676794169885683455619165740080213899527301865819260883557388454989568202807035658163486658306676498187085404563262324793183299051695644636519059289285 : Int) * 747337576636 + (1 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) * (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) = (-88676794169578365154725360810385827059819472273843075185000912646732887925553257362916890407510626190627308122388526719505055991283960771278598060504261 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 * 747337576636 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) / q11EdgeS005G008082P05LogDown)) = N3.frac (-88676794169578365154725360810385827059819472273843075185000912646732887925553257362916890407510626190627308122388526719505055991283960771278598060504261) (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-88676794169578365154725360810385827059819472273843075185000912646732887925553257362916890407510626190627308122388526719505055991283960771278598060504261 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264) * (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Int) = (33625924700593308717015322707846195507220234652776595762326059771301177822961505607142375371379440916645890798966353142937117488072794583364570341563390145147826559351 : Int) * 229670514245869248943113416879179945542731290181917433927106838261095264344406560097443522732066424768353267160053688729793919006255039087136536489099264 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) / q11EdgeS005G008082P05LogDown)) + ((q11EdgeS005G008082P05LogK : Rat) * L2.hi)) = N3.frac (33625924700593308717015322707846195507220234652776595762326059771301177822961505607142375371379440916645890798966353142937117488072794583364570341563390145147826559351) (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (337597114681 : Int) * 109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 ≤ (33625924500064874640098226492751792632473249065013285869227020459793512532884832536504731652094458143954813463649693627998755390125108331849449339897784104628523935369 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (33625924500064874640098226492751792632473249065013285869227020459793512532884832536504731652094458143954813463649693627998755390125108331849449339897784104628523935369 : Int) * 1099511627776 < ((337597114681 : Int)+1) * 109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogK : Rat) * L2.lo))) = N3.frac (337597114681) 1099511627776 := root129_rdn_cert (337597114681 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((337597116695 : Int)-1) * 109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 < (33625924700593308717015322707846195507220234652776595762326059771301177822961505607142375371379440916645890798966353142937117488072794583364570341563390145147826559351 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (33625924700593308717015322707846195507220234652776595762326059771301177822961505607142375371379440916645890798966353142937117488072794583364570341563390145147826559351 : Int) * 1099511627776 ≤ (337597116695 : Int) * 109515435336050629111820896567907307406774182406386105502656382685229904339030532883378754964860165008713372783686489453217467787864226859634655232000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) / q11EdgeS005G008082P05LogDown)) + ((q11EdgeS005G008082P05LogK : Rat) * L2.hi))) = N3.frac (337597116695) 1099511627776 := root129_rup_cert (337597116695 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P05LogPositive.lo = N3.frac (337597114681) (1099511627776) := by simp only [q11EdgeS005G008082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P05LogPositive.hi = N3.frac (337597116695) (1099511627776) := by simp only [q11EdgeS005G008082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (337597114681 : Int) * 1099511627776 = (337597114681 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogK : Rat) * L2.lo))) = q11EdgeS005G008082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (337597116695 : Int) * 1099511627776 = (337597116695 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P05LogY * q11EdgeS005G008082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P05LogY) * q11EdgeS005G008082P05LogP6) / ((1 : Rat) - (q11EdgeS005G008082P05LogY ^ 2))))) + ((q11EdgeS005G008082P05LogUp - q11EdgeS005G008082P05LogDown) / q11EdgeS005G008082P05LogDown)) + ((q11EdgeS005G008082P05LogK : Rat) * L2.hi))) = q11EdgeS005G008082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P05LogValue : QI := ⟨((337597114681 : Rat) / 1099511627776), ((337597116695 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P05LogValue_exact : logI q11EdgeS005G008082P05LogArgument = q11EdgeS005G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P05LogArgument q11EdgeS005G008082P05LogK q11EdgeS005G008082P05LogPositive q11EdgeS005G008082P05LogValue q11EdgeS005G008082P05LogK_exact q11EdgeS005G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05LogArgument = N3.frac (2232282618991690309118896787810418768984089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1642109785989467266555552503568690506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1642109785989467266555552503568690506250000 < (2232282618991690309118896787810418768984089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P05LogPositive.lo = N3.frac (337597114681) (1099511627776) := by simp only [q11EdgeS005G008082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P05LogPositive.hi = N3.frac (337597116695) (1099511627776) := by simp only [q11EdgeS005G008082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P05LogValue.lo = N3.frac (337597114681) (1099511627776) := by simp only [q11EdgeS005G008082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P05LogValue.hi = N3.frac (337597116695) (1099511627776) := by simp only [q11EdgeS005G008082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (337597114681 : Int) * 1099511627776 = (337597114681 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P05LogPositive.lo = q11EdgeS005G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (337597116695 : Int) * 1099511627776 = (337597116695 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P05LogPositive.hi = q11EdgeS005G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P05AtanMagnitude : Rat := ((9165618924926353243 : Rat) / 47316658412500000000)
def q11EdgeS005G008082P05AtanReduced : Rat := ((9165618924926353243 : Rat) / 47316658412500000000)
def q11EdgeS005G008082P05AtanRatio : Rat := ((-10654182712794587028 : Rat) / 198432252574926353243)
def q11EdgeS005G008082P05AtanDown : Rat := ((-59034746747 : Rat) / 1099511627776)
def q11EdgeS005G008082P05AtanUp : Rat := ((-29517373373 : Rat) / 549755813888)
def q11EdgeS005G008082P05AtanIndex : Nat := 1
theorem q11EdgeS005G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P05AtanArgument = q11EdgeS005G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P05AtanArgument = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 47316658412500000000 ≤ (9165618924926353243 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P05AtanMagnitude = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9165618924926353243 : Int) * 47316658412500000000 = (9165618924926353243 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P05AtanArgument = q11EdgeS005G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P05AtanMagnitude = q11EdgeS005G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P05AtanMagnitude = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9165618924926353243 : Int) * 1 ≤ (1 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P05AtanReduced = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9165618924926353243 : Int) * 47316658412500000000 = (9165618924926353243 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P05AtanMagnitude = q11EdgeS005G008082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P05AtanIndex_exact : atIdx q11EdgeS005G008082P05AtanReduced = q11EdgeS005G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P05AtanReduced = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 47316658412500000000 ≤ (9165618924926353243 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9165618924926353243 : Int) * 8 < (3 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G008082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G008082P05AtanIndex]
theorem q11EdgeS005G008082P05AtanRatio_exact : (q11EdgeS005G008082P05AtanReduced - (q11EdgeS005G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P05AtanReduced * ((q11EdgeS005G008082P05AtanIndex : Rat) / 4)) = q11EdgeS005G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P05AtanReduced = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G008082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G008082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9165618924926353243 : Int) * 4 - (1 : Int) * 47316658412500000000) * (47316658412500000000 : Int) = (-2663545678198646757 : Int) * 47316658412500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P05AtanReduced - ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2663545678198646757) (47316658412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (189266633650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9165618924926353243 : Int) * (1 : Int) * (189266633650000000000 : Int) = (9165618924926353243 : Int) * 47316658412500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P05AtanReduced * ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (9165618924926353243) (189266633650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (189266633650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189266633650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 189266633650000000000 + (9165618924926353243 : Int) * 1) * (189266633650000000000 : Int) = (198432252574926353243 : Int) * 1 * 189266633650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P05AtanReduced * ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (198432252574926353243) (189266633650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47316658412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (189266633650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (198432252574926353243 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (198432252574926353243 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2663545678198646757 : Int) * 189266633650000000000 * (198432252574926353243 : Int) = (-10654182712794587028 : Int) * 47316658412500000000 * (198432252574926353243 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P05AtanReduced - ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P05AtanReduced * ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10654182712794587028) (198432252574926353243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P05AtanRatio = N3.frac (-10654182712794587028) (198432252574926353243) := by simp only [q11EdgeS005G008082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (198432252574926353243 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (198432252574926353243 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-10654182712794587028 : Int) * 198432252574926353243 = (-10654182712794587028 : Int) * 198432252574926353243 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P05AtanReduced - ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P05AtanReduced * ((q11EdgeS005G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P05AtanDown_exact : rdn q11EdgeS005G008082P05AtanRatio = q11EdgeS005G008082P05AtanDown := by
  have hBridge1 : q11EdgeS005G008082P05AtanRatio = N3.frac (-10654182712794587028) (198432252574926353243) := by simp only [q11EdgeS005G008082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (198432252574926353243 : Nat) := by decide +kernel
  have hInt3 : (-59034746747 : Int) * 198432252574926353243 ≤ (-10654182712794587028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10654182712794587028 : Int) * 1099511627776 < ((-59034746747 : Int)+1) * 198432252574926353243 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P05AtanRatio) = N3.frac (-59034746747) 1099511627776 := root129_rdn_cert (-59034746747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59034746747 : Int) * 1099511627776 = (-59034746747 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P05AtanRatio) = q11EdgeS005G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P05AtanUp_exact : rup q11EdgeS005G008082P05AtanRatio = q11EdgeS005G008082P05AtanUp := by
  have hBridge1 : q11EdgeS005G008082P05AtanRatio = N3.frac (-10654182712794587028) (198432252574926353243) := by simp only [q11EdgeS005G008082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (198432252574926353243 : Nat) := by decide +kernel
  have hInt3 : ((-59034746746 : Int)-1) * 198432252574926353243 < (-10654182712794587028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10654182712794587028 : Int) * 1099511627776 ≤ (-59034746746 : Int) * 198432252574926353243 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P05AtanRatio) = N3.frac (-59034746746) 1099511627776 := root129_rup_cert (-59034746746 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P05AtanUp = N3.frac (-29517373373) (549755813888) := by simp only [q11EdgeS005G008082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59034746746 : Int) * 549755813888 = (-29517373373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P05AtanRatio) = q11EdgeS005G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P05AtanH0 : Rat := ((8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G008082P05AtanH1 : Rat := ((2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G008082P05AtanH2 : Rat := ((1221909382477720029772881335358795584354994006553513265588176415712444645613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082P05AtanH3 : Rat := ((144365008658434501359682263376302693914659674103759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082P05AtanH4 : Rat := ((13266818103849579078029855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P05AtanP1 : Rat := ((3485101323482427082009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082P05AtanP2 : Rat := ((12145931234938964852753926685269718411476081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082P05AtanP3 : Rat := ((42329801021812336396536784727407587446164136252332671535328926729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082P05AtanP4 : Rat := ((147523645563865967822265913080234324358139061427016320036178027431732150542881235118561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082P05AtanP5 : Rat := ((514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082P05AtanP6 : Rat := ((1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082P05AtanH6_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 6 0 = q11EdgeS005G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P05AtanH5_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 5 1 = q11EdgeS005G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3485101323482427082009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH6)) = q11EdgeS005G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 5 0 q11EdgeS005G008082P05AtanH6 q11EdgeS005G008082P05AtanH5 q11EdgeS005G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2875701281f99b76 : q11EdgeS005G008082P05AtanH4 = N3.frac (13266818103849579078029855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanH4_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 4 2 = q11EdgeS005G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH4 = N3.frac (13266818103849579078029855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2875701281f99b76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3485101323482427082009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3485101323482427082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH5) = N3.frac (-3485101323482427082009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3485101323482427082009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266818103849579078029855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH5)) = N3.frac (13266818103849579078029855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266818103849579078029855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266818103849579078029855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH5)) = q11EdgeS005G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 4 1 q11EdgeS005G008082P05AtanH5 q11EdgeS005G008082P05AtanH4 q11EdgeS005G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_27a27c7fea14aa43 : q11EdgeS005G008082P05AtanH3 = N3.frac (144365008658434501359682263376302693914659674103759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanH3_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 3 3 = q11EdgeS005G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH3 = N3.frac (144365008658434501359682263376302693914659674103759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27a27c7fea14aa43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH4 = N3.frac (13266818103849579078029855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2875701281f99b76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3485101323482427082009 : Int) * (13266818103849579078029855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46236205332126791783219294658475004468235378695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH4) = N3.frac (-46236205332126791783219294658475004468235378695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46236205332126791783219294658475004468235378695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144365008658434501359682263376302693914659674103759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH4)) = N3.frac (144365008658434501359682263376302693914659674103759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144365008658434501359682263376302693914659674103759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144365008658434501359682263376302693914659674103759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH4)) = q11EdgeS005G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 3 2 q11EdgeS005G008082P05AtanH4 q11EdgeS005G008082P05AtanH3 q11EdgeS005G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06d7cc328dd21e6e : q11EdgeS005G008082P05AtanH2 = N3.frac (1221909382477720029772881335358795584354994006553513265588176415712444645613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanH2_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 2 4 = q11EdgeS005G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH2 = N3.frac (1221909382477720029772881335358795584354994006553513265588176415712444645613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d7cc328dd21e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH3 = N3.frac (144365008658434501359682263376302693914659674103759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27a27c7fea14aa43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3485101323482427082009 : Int) * (144365008658434501359682263376302693914659674103759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-503126682740062125668766531209389422690466796258134478019336356668171831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH3) = N3.frac (-503126682740062125668766531209389422690466796258134478019336356668171831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-503126682740062125668766531209389422690466796258134478019336356668171831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221909382477720029772881335358795584354994006553513265588176415712444645613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH3)) = N3.frac (1221909382477720029772881335358795584354994006553513265588176415712444645613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221909382477720029772881335358795584354994006553513265588176415712444645613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221909382477720029772881335358795584354994006553513265588176415712444645613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH3)) = q11EdgeS005G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 2 3 q11EdgeS005G008082P05AtanH3 q11EdgeS005G008082P05AtanH2 q11EdgeS005G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5fa335adad35f52b : q11EdgeS005G008082P05AtanH1 = N3.frac (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanH1_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 1 5 = q11EdgeS005G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH1 = N3.frac (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fa335adad35f52b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH2 = N3.frac (1221909382477720029772881335358795584354994006553513265588176415712444645613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d7cc328dd21e6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3485101323482427082009 : Int) * (1221909382477720029772881335358795584354994006553513265588176415712444645613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4258478006048697271653213719799528916339510822709813523167699227181815403313799655210015693076517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH2) = N3.frac (-4258478006048697271653213719799528916339510822709813523167699227181815403313799655210015693076517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4258478006048697271653213719799528916339510822709813523167699227181815403313799655210015693076517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH2)) = N3.frac (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH2)) = q11EdgeS005G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 1 4 q11EdgeS005G008082P05AtanH2 q11EdgeS005G008082P05AtanH1 q11EdgeS005G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9aece1544b6bfb09 : q11EdgeS005G008082P05AtanH0 = N3.frac (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanH0_exact : hsum (-q11EdgeS005G008082P05AtanDown ^ 2) 0 6 = q11EdgeS005G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge8 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (-3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P05AtanH0 = N3.frac (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aece1544b6bfb09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P05AtanH1 = N3.frac (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fa335adad35f52b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3485101323482427082009 : Int) * (2462806548482602447894596856906033163449784212499224135765665357807481967873326035621311194718668763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8583130361597906010377616756195048691895318701996021921667168641464018577111412494903190534419020269732726432011107584867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH1) = N3.frac (-8583130361597906010377616756195048691895318701996021921667168641464018577111412494903190534419020269732726432011107584867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8583130361597906010377616756195048691895318701996021921667168641464018577111412494903190534419020269732726432011107584867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH1)) = N3.frac (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P05AtanDown ^ 2)) * q11EdgeS005G008082P05AtanH1)) = q11EdgeS005G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P05AtanDown ^ 2) 0 5 q11EdgeS005G008082P05AtanH1 q11EdgeS005G008082P05AtanH0 q11EdgeS005G008082P05AtanH1_exact hBridge33
theorem q11EdgeS005G008082P05AtanP0_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a519e30dec7f51d8 : q11EdgeS005G008082P05AtanP1 = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP1_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP1 = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a519e30dec7f51d8
  have hBridge2 : q11EdgeS005G008082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP0 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3485101323482427082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3485101323482427082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP0 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 0 q11EdgeS005G008082P05AtanP0 q11EdgeS005G008082P05AtanP1 q11EdgeS005G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43c4dee902b1b85b : q11EdgeS005G008082P05AtanP2 = N3.frac (12145931234938964852753926685269718411476081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP2_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP2 = N3.frac (12145931234938964852753926685269718411476081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43c4dee902b1b85b
  have hBridge2 : q11EdgeS005G008082P05AtanP1 = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a519e30dec7f51d8
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3485101323482427082009 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12145931234938964852753926685269718411476081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP1 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (12145931234938964852753926685269718411476081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12145931234938964852753926685269718411476081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12145931234938964852753926685269718411476081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP1 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 1 q11EdgeS005G008082P05AtanP1 q11EdgeS005G008082P05AtanP2 q11EdgeS005G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c2750c7408da457 : q11EdgeS005G008082P05AtanP3 = N3.frac (42329801021812336396536784727407587446164136252332671535328926729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP3_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP3 = N3.frac (42329801021812336396536784727407587446164136252332671535328926729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c2750c7408da457
  have hBridge2 : q11EdgeS005G008082P05AtanP2 = N3.frac (12145931234938964852753926685269718411476081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43c4dee902b1b85b
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12145931234938964852753926685269718411476081 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42329801021812336396536784727407587446164136252332671535328926729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP2 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (42329801021812336396536784727407587446164136252332671535328926729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42329801021812336396536784727407587446164136252332671535328926729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42329801021812336396536784727407587446164136252332671535328926729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP2 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 2 q11EdgeS005G008082P05AtanP2 q11EdgeS005G008082P05AtanP3 q11EdgeS005G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d9b73c40fc774eb : q11EdgeS005G008082P05AtanP4 = N3.frac (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP4_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP4 = N3.frac (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d9b73c40fc774eb
  have hBridge2 : q11EdgeS005G008082P05AtanP3 = N3.frac (42329801021812336396536784727407587446164136252332671535328926729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c2750c7408da457
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42329801021812336396536784727407587446164136252332671535328926729 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP3 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP3 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 3 q11EdgeS005G008082P05AtanP3 q11EdgeS005G008082P05AtanP4 q11EdgeS005G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e735ebbb9075714d : q11EdgeS005G008082P05AtanP5 = N3.frac (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP5_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP5 = N3.frac (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e735ebbb9075714d
  have hBridge2 : q11EdgeS005G008082P05AtanP4 = N3.frac (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d9b73c40fc774eb
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147523645563865967822265913080234324358139061427016320036178027431732150542881235118561 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP4 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP4 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 4 q11EdgeS005G008082P05AtanP4 q11EdgeS005G008082P05AtanP5 q11EdgeS005G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ad432d2ae8889ce : q11EdgeS005G008082P05AtanP6 = N3.frac (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanP6_exact : (q11EdgeS005G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P05AtanP6 = N3.frac (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ad432d2ae8889ce
  have hBridge2 : q11EdgeS005G008082P05AtanP5 = N3.frac (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e735ebbb9075714d
  have hBridge3 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59034746747 : Int) * (-59034746747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3485101323482427082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P05AtanDown ^ 2) = (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanDown) := pow_two q11EdgeS005G008082P05AtanDown
  have hBridge10 : (q11EdgeS005G008082P05AtanDown ^ 2) = N3.frac (3485101323482427082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (514134852399581767308760178839404081756325038991333504174352942060134657125362658582443502441892238385069049 : Int) * (3485101323482427082009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P05AtanP5 * (q11EdgeS005G008082P05AtanDown ^ 2)) = N3.frac (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P05AtanP5 * (q11EdgeS005G008082P05AtanDown ^ 2)) = q11EdgeS005G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P05AtanDown ^ 2) 5 q11EdgeS005G008082P05AtanP5 q11EdgeS005G008082P05AtanP6 q11EdgeS005G008082P05AtanP5_exact hBridge19
def q11EdgeS005G008082P05AtanSeries : QI := ⟨((-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883 : Rat) / (45045 * 2 ^ 520)), ((-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082P05AtanShifted : QI := ⟨((2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P05AtanPositive : QI := ⟨((2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P05AtanValue : QI := ⟨((210378772615 : Rat) / 1099511627776), ((210378772617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_696e7a124bd2f2d7 : q11EdgeS005G008082P05AtanSeries.lo = N3.frac (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c98ccac7edd51b2c : q11EdgeS005G008082P05AtanSeries.hi = N3.frac (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanSeries_exact : atser q11EdgeS005G008082P05AtanRatio = q11EdgeS005G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P05AtanRatio q11EdgeS005G008082P05AtanDown q11EdgeS005G008082P05AtanUp q11EdgeS005G008082P05AtanH0 q11EdgeS005G008082P05AtanP6 q11EdgeS005G008082P05AtanSeries
    q11EdgeS005G008082P05AtanDown_exact q11EdgeS005G008082P05AtanUp_exact q11EdgeS005G008082P05AtanH0_exact q11EdgeS005G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05AtanDown = N3.frac (-59034746747) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P05AtanUp = N3.frac (-29517373373) (549755813888) := by simp only [q11EdgeS005G008082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P05AtanH0 = N3.frac (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9aece1544b6bfb09
  have hBridge7 : q11EdgeS005G008082P05AtanP6 = N3.frac (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ad432d2ae8889ce
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-59034746747 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-59034746747 : Int) * (8938912697209540357147382314234241095860535253451263450036567501771879991711243326896817958581258565655671764453558956962973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-527706447273307908576471646274805196329866448719360795480086250356273409076749708955847381585006134844007054618674489867142583311198831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) = N3.frac (-527706447273307908576471646274805196329866448719360795480086250356273409076749708955847381585006134844007054618674489867142583311198831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082P05AtanDown) = N3.frac (59034746747) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59034746747) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59034746747 : Int) * (1791812054546224718496696392457688171881639256396870941272195632101307549719507785923071582418811109859379464760786110823050639441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) = N3.frac (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat)) = N3.frac (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-527706447273307908576471646274805196329866448719360795480086250356273409076749708955847381585006134844007054618674489867142583311198831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) - (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat))) = N3.frac (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-527706447273307908576471646274805196329866448719360795480086250356273409076749708955847381585006134844007054618674489867142583311198831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (105779170858358126261403838084888142140129979960602675741247579133740274645250253027463222492447051559378461484725418989073870229355844648427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8293453340715501792541396856802802730342343484126935501260671512467259673689876034354701545219364889870412674147144193825838151072925124763467155957639909043773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) + (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat))) = N3.frac (-8293453340715501792541396856802802730342343484126935501260671512467259673689876034354701545219364889870412674147144193825838151072925124763467155957639909043773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-29517373373 : Int) * 1099511627776 - (-59034746747 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082P05AtanUp - q11EdgeS005G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8293453340715501792541396856802802730342343484126935501260671512467259673689876034354701545219364889870412674147144193825838151072925124763467155957639909043773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) + (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P05AtanUp - q11EdgeS005G008082P05AtanDown)) = N3.frac (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082P05AtanSeries.lo = N3.frac (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696e7a124bd2f2d7
  have hBridge53 : q11EdgeS005G008082P05AtanSeries.hi = N3.frac (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98ccac7edd51b2c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) - (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat))) = q11EdgeS005G008082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082P05AtanDown * q11EdgeS005G008082P05AtanH0) + (((-q11EdgeS005G008082P05AtanDown) * q11EdgeS005G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P05AtanUp - q11EdgeS005G008082P05AtanDown)) = q11EdgeS005G008082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bef676de2bd1f2d7 : q11EdgeS005G008082P05AtanShifted.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bcdec5416d4c24a : q11EdgeS005G008082P05AtanShifted.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanShifted_exact : atanS q11EdgeS005G008082P05AtanReduced = q11EdgeS005G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P05AtanReduced q11EdgeS005G008082P05AtanRatio q11EdgeS005G008082P05AtanIndex q11EdgeS005G008082P05AtanSeries q11EdgeS005G008082P05AtanShifted
    q11EdgeS005G008082P05AtanIndex_exact q11EdgeS005G008082P05AtanRatio_exact q11EdgeS005G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P05AtanSeries.lo = N3.frac (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696e7a124bd2f2d7
  have hBridge9 : q11EdgeS005G008082P05AtanSeries.hi = N3.frac (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98ccac7edd51b2c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8293453340715502525591050905224617721870941412401760532361432639443802560535599431174804836803618370190544546805211500318576240220078719045387845393643322642883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G008082P05AtanSeries.lo) = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8293453340574882629092412986740218683126310307884489897924327886976808948443551164379565202861045701457917678306249789713474389744599670698993615146018068065853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G008082P05AtanSeries.hi) = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P05AtanShifted.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef676de2bd1f2d7
  have hBridge21 : q11EdgeS005G008082P05AtanShifted.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bcdec5416d4c24a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G008082P05AtanSeries.lo) = q11EdgeS005G008082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G008082P05AtanSeries.hi) = q11EdgeS005G008082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f2d6834f04d80c1d : q11EdgeS005G008082P05AtanPositive.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f500140a6fec205 : q11EdgeS005G008082P05AtanPositive.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P05AtanPositive_exact : atanP q11EdgeS005G008082P05AtanMagnitude = q11EdgeS005G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P05AtanMagnitude q11EdgeS005G008082P05AtanReduced q11EdgeS005G008082P05AtanShifted q11EdgeS005G008082P05AtanPositive
    q11EdgeS005G008082P05AtanReduced_exact q11EdgeS005G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05AtanMagnitude = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9165618924926353243 : Int) * 1 ≤ (1 : Int) * 47316658412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P05AtanShifted.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef676de2bd1f2d7
  have hBridge10 : q11EdgeS005G008082P05AtanShifted.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bcdec5416d4c24a
  have hBridge11 : q11EdgeS005G008082P05AtanPositive.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d6834f04d80c1d
  have hBridge12 : q11EdgeS005G008082P05AtanPositive.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f500140a6fec205
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P05AtanShifted.lo = q11EdgeS005G008082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P05AtanShifted.hi = q11EdgeS005G008082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P05AtanValue_exact : atanI q11EdgeS005G008082P05AtanArgument = q11EdgeS005G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P05AtanArgument q11EdgeS005G008082P05AtanMagnitude q11EdgeS005G008082P05AtanPositive q11EdgeS005G008082P05AtanValue
    q11EdgeS005G008082P05AtanMagnitude_exact q11EdgeS005G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05AtanArgument = N3.frac (9165618924926353243) (47316658412500000000) := by simp only [q11EdgeS005G008082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (47316658412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 47316658412500000000 ≤ (9165618924926353243 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P05AtanPositive.lo = N3.frac (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d6834f04d80c1d
  have hBridge10 : q11EdgeS005G008082P05AtanPositive.hi = N3.frac (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f500140a6fec205
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (210378772615 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3516552857985678529803145036584330884872412334298155477249745456210389732668090598310131547534950261815578403827994362217616239768855143024820135499843942916075137647062810624 rfl
  have hInt13 : (2821282101877101251042226262633408850250925306305287220247446319886663817132590472921699213264111149548261987892443401014393538442845843629335732240853754502944635553754847149 : Int) * 1099511627776 < ((210378772615 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11228435135282492523671267952775589496287451762102829866977740511378644953236765934161558583347085014070590664824599977643402892342085609983898217026500249083924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P05AtanPositive.lo) = N3.frac (210378772615) 1099511627776 := root129_rdn_cert (210378772615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((210378772617 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3516629756237654377630177662485554141337113968695006496330862426008280949999789317350696664514600145134098986771837805892100762876768642744650194028502849527606546583789764607 rfl
  have hInt17 : (2821282101890511809438361853099429658790887199960290957879149359586404112948842406335610310470104810055510634391367363706087241409736970605031951703922954141079343682147379283 : Int) * 1099511627776 ≤ (210378772617 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11228358237030516675844235326874366239822750127705978847896623541580753735905067215120993466367435130752070081880756533968918369234172110264068158497841342472393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G008082P05AtanPositive.hi) = N3.frac (210378772617) 1099511627776 := root129_rup_cert (210378772617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P05AtanValue.lo = N3.frac (210378772615) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P05AtanValue.hi = N3.frac (210378772617) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (210378772615 : Int) * 1099511627776 = (210378772615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P05AtanPositive.lo) = q11EdgeS005G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (210378772617 : Int) * 1099511627776 = (210378772617 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P05AtanPositive.hi) = q11EdgeS005G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P05 : EV := ⟨⟨((34445115199 : Rat) / 1099511627776), ((17222557713 : Rat) / 549755813888)⟩, ⟨((337597114681 : Rat) / 2199023255552), ((337597116695 : Rat) / 2199023255552)⟩, ⟨((210378772615 : Rat) / 1099511627776), ((210378772617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082P05AtU_exact : edge q11EdgeS005G008082P05U q11EdgeS005G008082Y = q11EdgeS005G008082P05 := by
  refine q11Edge082_exact q11EdgeS005G008082P05U q11EdgeS005G008082Y q11EdgeS005G008082P05LogArgument q11EdgeS005G008082P05AtanArgument q11EdgeS005G008082P05LogValue q11EdgeS005G008082P05AtanValue q11EdgeS005G008082P05
    q11EdgeS005G008082P05LogArgument_exact q11EdgeS005G008082P05AtanArgument_exact q11EdgeS005G008082P05LogValue_exact q11EdgeS005G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P05U = N3.frac (284134186672716950533) (1281448315769882022500) := by simp only [q11EdgeS005G008082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1281448315769882022500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1281448315769882022500 ≤ (284134186672716950533 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P05LogValue.lo = N3.frac (337597114681) (1099511627776) := by simp only [q11EdgeS005G008082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P05LogValue.hi = N3.frac (337597116695) (1099511627776) := by simp only [q11EdgeS005G008082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (337597114681 : Int) * (2199023255552 : Int) = (337597114681 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) = N3.frac (337597114681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (337597116695 : Int) * (2199023255552 : Int) = (337597116695 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) = N3.frac (337597116695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P05AtanValue.lo = N3.frac (210378772615) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P05AtanValue.hi = N3.frac (210378772617) (1099511627776) := by simp only [q11EdgeS005G008082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((337597114681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1861426140871 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1861426140871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (284134186672716950533 : Int) * (-1861426140871 : Int) * (2817934647165913266388908113920000 : Int) = (-528894802587715833135149596534243 : Int) * 1281448315769882022500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-528894802587715833135149596534243) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (210378772615 : Int) * (8806045772393478957465337856 : Int) = (1928668975956336847401953125 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.lo) = N3.frac (1928668975956336847401953125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-528894802587715833135149596534243 : Int) * 8806045772393478957465337856 + (1928668975956336847401953125 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (88279269718311958033475403465757 : Int) * 2817934647165913266388908113920000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.lo)) = N3.frac (88279269718311958033475403465757) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((337597116695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1861426138857 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1861426138857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (284134186672716950533 : Int) * (-1861426138857 : Int) * (2817934647165913266388908113920000 : Int) = (-528894802015469581176297658160781 : Int) * 1281448315769882022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-528894802015469581176297658160781) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (210378772617 : Int) * (8806045772393478957465337856 : Int) = (1928668975974672052536796875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.hi) = N3.frac (1928668975974672052536796875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-528894802015469581176297658160781 : Int) * 8806045772393478957465337856 + (1928668975974672052536796875 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (88279270296425475635477341839219 : Int) * 2817934647165913266388908113920000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.hi)) = N3.frac (88279270296425475635477341839219) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt79 : (34445115199 : Int) * 2817934647165913266388908113920000 ≤ (88279269718311958033475403465757 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (88279269718311958033475403465757 : Int) * 1099511627776 < ((34445115199 : Int)+1) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.lo))) = N3.frac (34445115199) 1099511627776 := root129_rdn_cert (34445115199 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((34445115426 : Int)-1) * 2817934647165913266388908113920000 < (88279270296425475635477341839219 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (88279270296425475635477341839219 : Int) * 1099511627776 ≤ (34445115426 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.hi))) = N3.frac (34445115426) 1099511627776 := root129_rup_cert (34445115426 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P05.g.lo = N3.frac (34445115199) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (34445115199 : Int) * 1099511627776 = (34445115199 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.lo))) = q11EdgeS005G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P05.g.hi = N3.frac (17222557713) (549755813888) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (34445115426 : Int) * 549755813888 = (17222557713 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P05AtanValue.hi))) = q11EdgeS005G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P05.l.lo = N3.frac (337597114681) (2199023255552) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (337597114681 : Int) * 2199023255552 = (337597114681 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.lo) = q11EdgeS005G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P05.l.hi = N3.frac (337597116695) (2199023255552) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (337597116695 : Int) * 2199023255552 = (337597116695 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P05LogValue.hi) = q11EdgeS005G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P05.a.lo = N3.frac (210378772615) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (210378772615 : Int) * 1099511627776 = (210378772615 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P05AtanValue.lo = q11EdgeS005G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P05.a.hi = N3.frac (210378772617) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (210378772617 : Int) * 1099511627776 = (210378772617 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P05AtanValue.hi = q11EdgeS005G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P05_exact : edge (q11EdgeS005G008082X - pinnedEdge 5) q11EdgeS005G008082Y = q11EdgeS005G008082P05 := by
  rw [q11EdgeS005G008082P05U_exact]
  exact q11EdgeS005G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
