/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G005.Coordinates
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

def q11EdgeS005G005082F00U : Rat := ((635980254094493383101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082F00LogArgument : Rat := ((568480947918812634201615574757872352376201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082F00AtanArgument : Rat := ((211993418031497794367 : Rat) / 134993853490000000000)
theorem q11EdgeS005G005082F00U_exact : q11EdgeS005G005082X + frequencyEdge 0 = q11EdgeS005G005082F00U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 2 + (1 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (635980254094493383101 : Int) * 356375797868763245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X + frequencyEdge 0) = N3.frac (635980254094493383101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082F00U = N3.frac (635980254094493383101) (356375797868763245000) := by simp only [q11EdgeS005G005082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (635980254094493383101 : Int) * 356375797868763245000 = (635980254094493383101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X + frequencyEdge 0) = q11EdgeS005G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082F00LogArgument_exact : q11EdgeS005G005082F00U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082F00LogArgument := by
  have hBridge1 : q11EdgeS005G005082F00U = N3.frac (635980254094493383101) (356375797868763245000) := by simp only [q11EdgeS005G005082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (635980254094493383101 : Int) * (635980254094493383101 : Int) * (127003709306597597437112105862930025000000 : Int) = (404470883598096367580715574757872352376201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00U * q11EdgeS005G005082F00U) = N3.frac (404470883598096367580715574757872352376201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00U ^ 2) = (q11EdgeS005G005082F00U * q11EdgeS005G005082F00U) := pow_two q11EdgeS005G005082F00U
  have hBridge8 : (q11EdgeS005G005082F00U ^ 2) = N3.frac (404470883598096367580715574757872352376201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((404470883598096367580715574757872352376201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082F00U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082F00LogArgument = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 = (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082F00U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082F00AtanArgument_exact : q11EdgeS005G005082F00U / q11EdgeS005G005082Y = q11EdgeS005G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G005082F00U = N3.frac (635980254094493383101) (356375797868763245000) := by simp only [q11EdgeS005G005082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (635980254094493383101 : Int) * 71275159573752649 * (134993853490000000000 : Int) = (211993418031497794367 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00U / q11EdgeS005G005082Y) = N3.frac (211993418031497794367) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082F00AtanArgument = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (211993418031497794367 : Int) * 134993853490000000000 = (211993418031497794367 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F00U / q11EdgeS005G005082Y) = q11EdgeS005G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082F00LogK : Int := 2
def q11EdgeS005G005082F00LogDown : Rat := ((1230380230267 : Rat) / 1099511627776)
def q11EdgeS005G005082F00LogUp : Rat := ((307595057567 : Rat) / 274877906944)
def q11EdgeS005G005082F00LogY : Rat := ((130868602491 : Rat) / 2329891858043)
theorem q11EdgeS005G005082F00LogK_exact : logRed q11EdgeS005G005082F00LogArgument = q11EdgeS005G005082F00LogK := by
  have hBridge1 : q11EdgeS005G005082F00LogArgument = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-30901915972991423027261098310756653936199 : Int) * 568480947918812634201615574757872352376201 + (138319979634808050911755673514800406521500 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082F00LogArgument.num = (568480947918812634201615574757872352376201 : Int) ∧ q11EdgeS005G005082F00LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-30901915972991423027261098310756653936199) (138319979634808050911755673514800406521500) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 568480947918812634201615574757872352376201 := by decide +kernel
  have hInt6 : (568480947918812634201615574757872352376201 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 568480947918812634201615574757872352376201 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (568480947918812634201615574757872352376201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F00LogArgument / pow2z (2 : Int)) = N3.frac (568480947918812634201615574757872352376201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (508014837226390389748448423451720100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (568480947918812634201615574757872352376201 : Int) * 3 ≤ (4 : Int) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (508014837226390389748448423451720100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 508014837226390389748448423451720100000000 ≤ (568480947918812634201615574757872352376201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 568480947918812634201615574757872352376201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G005082F00LogDown_exact : rdn (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK) = q11EdgeS005G005082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogArgument = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (568480947918812634201615574757872352376201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK) = N3.frac (568480947918812634201615574757872352376201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508014837226390389748448423451720100000000 : Nat) := by decide +kernel
  have hInt17 : (1230380230267 : Int) * 508014837226390389748448423451720100000000 ≤ (568480947918812634201615574757872352376201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (568480947918812634201615574757872352376201 : Int) * 1099511627776 < ((1230380230267 : Int)+1) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK)) = N3.frac (1230380230267) 1099511627776 := root129_rdn_cert (1230380230267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F00LogDown = N3.frac (1230380230267) (1099511627776) := by simp only [q11EdgeS005G005082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1230380230267 : Int) * 1099511627776 = (1230380230267 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK)) = q11EdgeS005G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F00LogUp_exact : rup (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK) = q11EdgeS005G005082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogArgument = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (568480947918812634201615574757872352376201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (568480947918812634201615574757872352376201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK) = N3.frac (568480947918812634201615574757872352376201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508014837226390389748448423451720100000000 : Nat) := by decide +kernel
  have hInt17 : ((1230380230268 : Int)-1) * 508014837226390389748448423451720100000000 < (568480947918812634201615574757872352376201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (568480947918812634201615574757872352376201 : Int) * 1099511627776 ≤ (1230380230268 : Int) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK)) = N3.frac (1230380230268) 1099511627776 := root129_rup_cert (1230380230268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F00LogUp = N3.frac (307595057567) (274877906944) := by simp only [q11EdgeS005G005082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1230380230268 : Int) * 274877906944 = (307595057567 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082F00LogArgument / pow2z q11EdgeS005G005082F00LogK)) = q11EdgeS005G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F00LogY_exact : logCoordinate q11EdgeS005G005082F00LogDown = q11EdgeS005G005082F00LogY := by
  have hBridge1 : q11EdgeS005G005082F00LogDown = N3.frac (1230380230267) (1099511627776) := by simp only [q11EdgeS005G005082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1230380230267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (130868602491 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082F00LogDown - (1 : Rat)) = N3.frac (130868602491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1230380230267 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2329891858043 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F00LogDown + (1 : Rat)) = N3.frac (2329891858043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (130868602491 : Int) * 1099511627776 * (2329891858043 : Int) = (130868602491 : Int) * 1099511627776 * (2329891858043 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082F00LogDown - (1 : Rat)) / (q11EdgeS005G005082F00LogDown + (1 : Rat))) = N3.frac (130868602491) (2329891858043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082F00LogDown = ((q11EdgeS005G005082F00LogDown - (1 : Rat)) / (q11EdgeS005G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082F00LogDown = N3.frac (130868602491) (2329891858043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130868602491 : Int) * 2329891858043 = (130868602491 : Int) * 2329891858043 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082F00LogDown = q11EdgeS005G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082F00LogH0 : Rat := ((165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308 : Rat) / 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715)
def q11EdgeS005G005082F00LogH1 : Rat := ((30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059 : Rat) / 91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105)
def q11EdgeS005G005082F00LogH2 : Rat := ((1122257812240732639881031333775789649984830242996839362332932283466801025568 : Rat) / 5598641082016267851374920633876729227522412302153504185845239625708337446715)
def q11EdgeS005G005082F00LogH3 : Rat := ((29539980490668041934192915746785240691912078030645 : Rat) / 206272387262844462165411191688856142569254648099607)
def q11EdgeS005G005082F00LogH4 : Rat := ((5442408735635201622212188 : Rat) / 48855564631575565774108641)
def q11EdgeS005G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F00LogP1 : Rat := ((17126591117947371405081 : Rat) / 5428396070175062863789849)
def q11EdgeS005G005082F00LogP2 : Rat := ((293320123321353793071417639110119148192616561 : Rat) / 29467483894692066023630170241265163224179235442801)
def q11EdgeS005G005082F00LogP3 : Rat := ((5023573818790725506200680624013656239591594754518250650024440146441 : Rat) / 159961173771893367182140589539335120786354637204385833881292560734523927049)
def q11EdgeS005G005082F00LogP4 : Rat := ((86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721 : Rat) / 868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601)
def q11EdgeS005G005082F00LogP5 : Rat := ((1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401 : Rat) / 4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249)
def q11EdgeS005G005082F00LogP6 : Rat := ((25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481 : Rat) / 25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401)
theorem q11EdgeS005G005082F00LogH6_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 6 0 = q11EdgeS005G005082F00LogH6 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082F00LogH5_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 5 1 = q11EdgeS005G005082F00LogH5 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5428396070175062863789849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH6)) = q11EdgeS005G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 5 0 q11EdgeS005G005082F00LogH6 q11EdgeS005G005082F00LogH5 q11EdgeS005G005082F00LogH6_exact hBridge32
theorem q11EdgeS005G005082F00LogH4_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 4 2 = q11EdgeS005G005082F00LogH4 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH4 = N3.frac (5442408735635201622212188) (48855564631575565774108641) := by simp only [q11EdgeS005G005082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (1 : Int) * (5428396070175062863789849 : Int) = (1556962828904306491371 : Int) * 5428396070175062863789849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH5) = N3.frac (1556962828904306491371) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48855564631575565774108641 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5428396070175062863789849 + (1556962828904306491371 : Int) * 9) * (48855564631575565774108641 : Int) = (5442408735635201622212188 : Int) * 9 * 5428396070175062863789849 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH5)) = N3.frac (5442408735635201622212188) (48855564631575565774108641) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48855564631575565774108641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48855564631575565774108641 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5442408735635201622212188 : Int) * 48855564631575565774108641 = (5442408735635201622212188 : Int) * 48855564631575565774108641 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH5)) = q11EdgeS005G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 4 1 q11EdgeS005G005082F00LogH5 q11EdgeS005G005082F00LogH4 q11EdgeS005G005082F00LogH5_exact hBridge32
theorem q11EdgeS005G005082F00LogH3_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 3 3 = q11EdgeS005G005082F00LogH3 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH3 = N3.frac (29539980490668041934192915746785240691912078030645) (206272387262844462165411191688856142569254648099607) := by simp only [q11EdgeS005G005082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH4 = N3.frac (5442408735635201622212188) (48855564631575565774108641) := by simp only [q11EdgeS005G005082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48855564631575565774108641 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (5442408735635201622212188 : Int) * (29467483894692066023630170241265163224179235442801 : Int) = (10356656567996558651820786502868209676120369692 : Int) * 5428396070175062863789849 * 48855564631575565774108641 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH4) = N3.frac (10356656567996558651820786502868209676120369692) (29467483894692066023630170241265163224179235442801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (206272387262844462165411191688856142569254648099607 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29467483894692066023630170241265163224179235442801 + (10356656567996558651820786502868209676120369692 : Int) * 7) * (206272387262844462165411191688856142569254648099607 : Int) = (29539980490668041934192915746785240691912078030645 : Int) * 7 * 29467483894692066023630170241265163224179235442801 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH4)) = N3.frac (29539980490668041934192915746785240691912078030645) (206272387262844462165411191688856142569254648099607) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206272387262844462165411191688856142569254648099607 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (206272387262844462165411191688856142569254648099607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29539980490668041934192915746785240691912078030645 : Int) * 206272387262844462165411191688856142569254648099607 = (29539980490668041934192915746785240691912078030645 : Int) * 206272387262844462165411191688856142569254648099607 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH4)) = q11EdgeS005G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 3 2 q11EdgeS005G005082F00LogH4 q11EdgeS005G005082F00LogH3 q11EdgeS005G005082F00LogH4_exact hBridge32
theorem q11EdgeS005G005082F00LogH2_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 2 4 = q11EdgeS005G005082F00LogH2 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH2 = N3.frac (1122257812240732639881031333775789649984830242996839362332932283466801025568) (5598641082016267851374920633876729227522412302153504185845239625708337446715) := by simp only [q11EdgeS005G005082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH3 = N3.frac (29539980490668041934192915746785240691912078030645) (206272387262844462165411191688856142569254648099607) := by simp only [q11EdgeS005G005082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (206272387262844462165411191688856142569254648099607 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1119728216403253570274984126775345845504482460430700837169047925141667489343 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (29539980490668041934192915746785240691912078030645 : Int) * (1119728216403253570274984126775345845504482460430700837169047925141667489343 : Int) = (505919167495813921209441400088760896069556513227705032776871665026707245 : Int) * 5428396070175062863789849 * 206272387262844462165411191688856142569254648099607 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH3) = N3.frac (505919167495813921209441400088760896069556513227705032776871665026707245) (1119728216403253570274984126775345845504482460430700837169047925141667489343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1119728216403253570274984126775345845504482460430700837169047925141667489343 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5598641082016267851374920633876729227522412302153504185845239625708337446715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1119728216403253570274984126775345845504482460430700837169047925141667489343 + (505919167495813921209441400088760896069556513227705032776871665026707245 : Int) * 5) * (5598641082016267851374920633876729227522412302153504185845239625708337446715 : Int) = (1122257812240732639881031333775789649984830242996839362332932283466801025568 : Int) * 5 * 1119728216403253570274984126775345845504482460430700837169047925141667489343 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH3)) = N3.frac (1122257812240732639881031333775789649984830242996839362332932283466801025568) (5598641082016267851374920633876729227522412302153504185845239625708337446715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5598641082016267851374920633876729227522412302153504185845239625708337446715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5598641082016267851374920633876729227522412302153504185845239625708337446715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1122257812240732639881031333775789649984830242996839362332932283466801025568 : Int) * 5598641082016267851374920633876729227522412302153504185845239625708337446715 = (1122257812240732639881031333775789649984830242996839362332932283466801025568 : Int) * 5598641082016267851374920633876729227522412302153504185845239625708337446715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH3)) = q11EdgeS005G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 2 3 q11EdgeS005G005082F00LogH3 q11EdgeS005G005082F00LogH2 q11EdgeS005G005082F00LogH3_exact hBridge32
theorem q11EdgeS005G005082F00LogH1_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 1 5 = q11EdgeS005G005082F00LogH1 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH1 = N3.frac (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059) (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105) := by simp only [q11EdgeS005G005082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH2 = N3.frac (1122257812240732639881031333775789649984830242996839362332932283466801025568) (5598641082016267851374920633876729227522412302153504185845239625708337446715) := by simp only [q11EdgeS005G005082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5598641082016267851374920633876729227522412302153504185845239625708337446715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (1122257812240732639881031333775789649984830242996839362332932283466801025568 : Int) * (30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035 : Int) = (19220450679169180456204063139908052120449290158189046299650320809520438532406167752864607966111008 : Int) * 5428396070175062863789849 * 5598641082016267851374920633876729227522412302153504185845239625708337446715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH2) = N3.frac (19220450679169180456204063139908052120449290158189046299650320809520438532406167752864607966111008) (30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035 + (19220450679169180456204063139908052120449290158189046299650320809520438532406167752864607966111008 : Int) * 3) * (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 : Int) = (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059 : Int) * 3 * 30391641247937770221620229988124365041841663473322487257081611755103604813464767039568142468995396035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH2)) = N3.frac (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059) (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059 : Int) * 91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 = (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059 : Int) * 91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH2)) = q11EdgeS005G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 1 4 q11EdgeS005G005082F00LogH2 q11EdgeS005G005082F00LogH1 q11EdgeS005G005082F00LogH2_exact hBridge32
theorem q11EdgeS005G005082F00LogH0_exact : hsum (q11EdgeS005G005082F00LogY ^ 2) 0 6 = q11EdgeS005G005082F00LogH0 := by
  have hBridge1 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge8 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F00LogH0 = N3.frac (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308) (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715) := by simp only [q11EdgeS005G005082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F00LogH1 = N3.frac (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059) (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105) := by simp only [q11EdgeS005G005082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17126591117947371405081 : Int) * (30449302599975277762988842177544089198203011343797054395980562717532166129061985542826736292893729059 : Int) * (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) = (173830918485476131714362487059409176283221548630950948808674967773192290016078256359553924965408907996402119385679516649593 : Int) * 5428396070175062863789849 * 91174923743813310664860689964373095125524990419967461771244835265310814440394301118704427406986188105 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH1) = N3.frac (173830918485476131714362487059409176283221548630950948808674967773192290016078256359553924965408907996402119385679516649593) (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 + (173830918485476131714362487059409176283221548630950948808674967773192290016078256359553924965408907996402119385679516649593 : Int) * 1) * (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) = (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308 : Int) * 1 * 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH1)) = N3.frac (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308) (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308 : Int) * 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 = (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308 : Int) * 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F00LogY ^ 2) * q11EdgeS005G005082F00LogH1)) = q11EdgeS005G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 0 5 q11EdgeS005G005082F00LogH1 q11EdgeS005G005082F00LogH0 q11EdgeS005G005082F00LogH1_exact hBridge32
theorem q11EdgeS005G005082F00LogP0_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F00LogP0 := by
  have hBridge1 : q11EdgeS005G005082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082F00LogP1_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F00LogP1 := by
  have hBridge1 : q11EdgeS005G005082F00LogP1 = N3.frac (17126591117947371405081) (5428396070175062863789849) := by simp only [q11EdgeS005G005082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17126591117947371405081 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 1 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP0 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17126591117947371405081 : Int) * 5428396070175062863789849 = (17126591117947371405081 : Int) * 5428396070175062863789849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP0 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 0 q11EdgeS005G005082F00LogP0 q11EdgeS005G005082F00LogP1 q11EdgeS005G005082F00LogP0_exact hBridge19
theorem q11EdgeS005G005082F00LogP2_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F00LogP2 := by
  have hBridge1 : q11EdgeS005G005082F00LogP2 = N3.frac (293320123321353793071417639110119148192616561) (29467483894692066023630170241265163224179235442801) := by simp only [q11EdgeS005G005082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP1 = N3.frac (17126591117947371405081) (5428396070175062863789849) := by simp only [q11EdgeS005G005082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17126591117947371405081 : Int) * (17126591117947371405081 : Int) * (29467483894692066023630170241265163224179235442801 : Int) = (293320123321353793071417639110119148192616561 : Int) * 5428396070175062863789849 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP1 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (293320123321353793071417639110119148192616561) (29467483894692066023630170241265163224179235442801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (293320123321353793071417639110119148192616561 : Int) * 29467483894692066023630170241265163224179235442801 = (293320123321353793071417639110119148192616561 : Int) * 29467483894692066023630170241265163224179235442801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP1 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 1 q11EdgeS005G005082F00LogP1 q11EdgeS005G005082F00LogP2 q11EdgeS005G005082F00LogP1_exact hBridge19
theorem q11EdgeS005G005082F00LogP3_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F00LogP3 := by
  have hBridge1 : q11EdgeS005G005082F00LogP3 = N3.frac (5023573818790725506200680624013656239591594754518250650024440146441) (159961173771893367182140589539335120786354637204385833881292560734523927049) := by simp only [q11EdgeS005G005082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP2 = N3.frac (293320123321353793071417639110119148192616561) (29467483894692066023630170241265163224179235442801) := by simp only [q11EdgeS005G005082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (29467483894692066023630170241265163224179235442801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159961173771893367182140589539335120786354637204385833881292560734523927049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (293320123321353793071417639110119148192616561 : Int) * (17126591117947371405081 : Int) * (159961173771893367182140589539335120786354637204385833881292560734523927049 : Int) = (5023573818790725506200680624013656239591594754518250650024440146441 : Int) * 29467483894692066023630170241265163224179235442801 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP2 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (5023573818790725506200680624013656239591594754518250650024440146441) (159961173771893367182140589539335120786354637204385833881292560734523927049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159961173771893367182140589539335120786354637204385833881292560734523927049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159961173771893367182140589539335120786354637204385833881292560734523927049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5023573818790725506200680624013656239591594754518250650024440146441 : Int) * 159961173771893367182140589539335120786354637204385833881292560734523927049 = (5023573818790725506200680624013656239591594754518250650024440146441 : Int) * 159961173771893367182140589539335120786354637204385833881292560734523927049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP2 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 2 q11EdgeS005G005082F00LogP2 q11EdgeS005G005082F00LogP3 q11EdgeS005G005082F00LogP2_exact hBridge19
theorem q11EdgeS005G005082F00LogP4_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F00LogP4 := by
  have hBridge1 : q11EdgeS005G005082F00LogP4 = N3.frac (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721) (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601) := by simp only [q11EdgeS005G005082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP3 = N3.frac (5023573818790725506200680624013656239591594754518250650024440146441) (159961173771893367182140589539335120786354637204385833881292560734523927049) := by simp only [q11EdgeS005G005082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (159961173771893367182140589539335120786354637204385833881292560734523927049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5023573818790725506200680624013656239591594754518250650024440146441 : Int) * (17126591117947371405081 : Int) * (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 : Int) = (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721 : Int) * 159961173771893367182140589539335120786354637204385833881292560734523927049 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP3 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721) (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721 : Int) * 868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 = (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721 : Int) * 868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP3 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 3 q11EdgeS005G005082F00LogP3 q11EdgeS005G005082F00LogP4 q11EdgeS005G005082F00LogP3_exact hBridge19
theorem q11EdgeS005G005082F00LogP5_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F00LogP5 := by
  have hBridge1 : q11EdgeS005G005082F00LogP5 = N3.frac (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401) (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249) := by simp only [q11EdgeS005G005082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP4 = N3.frac (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721) (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601) := by simp only [q11EdgeS005G005082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (86036694745254197323717799697687025620411379812030079101273556836506405213121195571466721 : Int) * (17126591117947371405081 : Int) * (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 : Int) = (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401 : Int) * 868332607083936292046292285374981858338333242094928207345188907288674423241850486844804070542725601 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP4 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401) (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401 : Int) * 4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 = (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401 : Int) * 4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP4 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 4 q11EdgeS005G005082F00LogP4 q11EdgeS005G005082F00LogP5 q11EdgeS005G005082F00LogP4_exact hBridge19
theorem q11EdgeS005G005082F00LogP6_exact : (q11EdgeS005G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F00LogP6 := by
  have hBridge1 : q11EdgeS005G005082F00LogP6 = N3.frac (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481) (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401) := by simp only [q11EdgeS005G005082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F00LogP5 = N3.frac (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401) (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249) := by simp only [q11EdgeS005G005082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge10 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge9.trans hBridge8
  have hInt11 : (4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1473515292041619818180686999992275260143016425862220257118443935608314324073395546420712652845800379225801809401 : Int) * (17126591117947371405081 : Int) * (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 : Int) = (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481 : Int) * 4713653311899306720792684909968738048474134169743379933520653020426177943664764867556565408622282022003933227848556936224249 * 5428396070175062863789849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F00LogP5 * (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481) (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481 : Int) * 25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 = (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481 : Int) * 25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F00LogP5 * (q11EdgeS005G005082F00LogY ^ 2)) = q11EdgeS005G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00LogY ^ 2) 5 q11EdgeS005G005082F00LogP5 q11EdgeS005G005082F00LogP6 q11EdgeS005G005082F00LogP5_exact hBridge19
def q11EdgeS005G005082F00LogPositive : QI := ⟨((411973677153 : Rat) / 274877906944), ((823947354307 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082F00LogPositive_exact : logPos q11EdgeS005G005082F00LogArgument q11EdgeS005G005082F00LogK = q11EdgeS005G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082F00LogArgument q11EdgeS005G005082F00LogK q11EdgeS005G005082F00LogDown q11EdgeS005G005082F00LogUp q11EdgeS005G005082F00LogY q11EdgeS005G005082F00LogH0 q11EdgeS005G005082F00LogP6 q11EdgeS005G005082F00LogPositive
    q11EdgeS005G005082F00LogDown_exact q11EdgeS005G005082F00LogUp_exact q11EdgeS005G005082F00LogY_exact q11EdgeS005G005082F00LogH0_exact q11EdgeS005G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00LogDown = N3.frac (1230380230267) (1099511627776) := by simp only [q11EdgeS005G005082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F00LogUp = N3.frac (307595057567) (274877906944) := by simp only [q11EdgeS005G005082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F00LogY = N3.frac (130868602491) (2329891858043) := by simp only [q11EdgeS005G005082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082F00LogH0 = N3.frac (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308) (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715) := by simp only [q11EdgeS005G005082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F00LogP6 = N3.frac (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481) (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401) := by simp only [q11EdgeS005G005082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1230380230267 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2329891858043 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2329891858043 ≤ (130868602491 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130868602491 : Int) * (165151696834961211359458334335965240872877917489649248622031530682689420318282848620839343226745279678134065094085172284498308 : Int) * (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) = (21613171763808681600804786469290411552585726047124804124933473893781151602444576815863751587514441285908347389403750926997259431014085228 : Int) * 2329891858043 * 164977865916475735227743971848905831696594695941018297673222855714916228028266770364479789301779870770137662974699492767848715 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0) = N3.frac (21613171763808681600804786469290411552585726047124804124933473893781151602444576815863751587514441285908347389403750926997259431014085228) (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (21613171763808681600804786469290411552585726047124804124933473893781151602444576815863751587514441285908347389403750926997259431014085228 : Int) * (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) = (43226343527617363201609572938580823105171452094249608249866947787562303204889153631727503175028882571816694778807501853994518862028170456 : Int) * 1 * 384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) = N3.frac (43226343527617363201609572938580823105171452094249608249866947787562303204889153631727503175028882571816694778807501853994518862028170456) (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (59616287586078700431623358719199795027115942548029365041475047751282958971964459037688811968416520357014954503828981531490246850459389501832688241536857194539243 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130868602491 : Int) * (25236293912839633024974318499306133731304801718104794789840952196352477417536847651019649987221667851891729484586884194058057524966481 : Int) * (59616287586078700431623358719199795027115942548029365041475047751282958971964459037688811968416520357014954503828981531490246850459389501832688241536857194539243 : Int) = (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 2329891858043 * 25587577114481866486569197007030066009103865330404489027691024586211608159007249463014132839425078863432671866395859408696738274058310287484673848401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) = N3.frac (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171) (59616287586078700431623358719199795027115942548029365041475047751282958971964459037688811968416520357014954503828981531490246850459389501832688241536857194539243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2329891858043 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (130868602491 : Int) * (130868602491 : Int) * (5428396070175062863789849 : Int) = (17126591117947371405081 : Int) * 2329891858043 * 2329891858043 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) = N3.frac (17126591117947371405081) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082F00LogY ^ 2) = (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogY) := pow_two q11EdgeS005G005082F00LogY
  have hBridge38 : (q11EdgeS005G005082F00LogY ^ 2) = N3.frac (17126591117947371405081) (5428396070175062863789849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5428396070175062863789849 - (17126591117947371405081 : Int) * 1) * (5428396070175062863789849 : Int) = (5411269479057115492384768 : Int) * 1 * 5428396070175062863789849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2)) = N3.frac (5411269479057115492384768) (5428396070175062863789849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59616287586078700431623358719199795027115942548029365041475047751282958971964459037688811968416520357014954503828981531490246850459389501832688241536857194539243 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5428396070175062863789849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59428198182089465699880507141215458381481894669912928171178338990323670128552199398913111759649302451297912848205565129036915049082174996016701635378779286142976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5411269479057115492384768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 5428396070175062863789849 * (59428198182089465699880507141215458381481894669912928171178338990323670128552199398913111759649302451297912848205565129036915049082174996016701635378779286142976 : Int) = (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 59616287586078700431623358719199795027115942548029365041475047751282958971964459037688811968416520357014954503828981531490246850459389501832688241536857194539243 * (5411269479057115492384768 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))) = N3.frac (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171) (59428198182089465699880507141215458381481894669912928171178338990323670128552199398913111759649302451297912848205565129036915049082174996016701635378779286142976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (59428198182089465699880507141215458381481894669912928171178338990323670128552199398913111759649302451297912848205565129036915049082174996016701635378779286142976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * (29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 : Int) = (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 1 * 59428198182089465699880507141215458381481894669912928171178338990323670128552199398913111759649302451297912848205565129036915049082174996016701635378779286142976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2)))) = N3.frac (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171) (29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G005082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G005082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G005082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((307595057567 : Int) * 1099511627776 - (1230380230267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1230380230267 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1230380230267 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1230380230267 : Int) = (1 : Int) * 1099511627776 * (1230380230267 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) / q11EdgeS005G005082F00LogDown) = N3.frac (1) (1230380230267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((43226343527617363201609572938580823105171452094249608249866947787562303204889153631727503175028882571816694778807501853994518862028170456 : Int) * 29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 - (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745) * (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) = (116954696711116846896602225484249088450384352790513507945215404981502601885214116001515963781355774583228010093285583478286030793174369349894842899739726637361119 : Int) * 384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 * 29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) = N3.frac (116954696711116846896602225484249088450384352790513507945215404981502601885214116001515963781355774583228010093285583478286030793174369349894842899739726637361119) (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((116954696711116846896602225484249088450384352790513507945215404981502601885214116001515963781355774583228010093285583478286030793174369349894842899739726637361119 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) * (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Int) = (148648431516615978582633458892080263211536895197310208977843010497427688506608249925213733833061887665997105316398091355985868964019021356526193580734566766620981887855202454447 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogK : Rat) * L2.lo)) = N3.frac (148648431516615978582633458892080263211536895197310208977843010497427688506608249925213733833061887665997105316398091355985868964019021356526193580734566766620981887855202454447) (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((43226343527617363201609572938580823105171452094249608249866947787562303204889153631727503175028882571816694778807501853994518862028170456 : Int) * 29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 + (3302638516425452935375679963169322074600214698806230227232823458097385747278683947586517665007665679611252608288905258944434834410449710088104171 : Int) * 384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745) * (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) = (116954696711117078081298375265954564747981774643058729960244321417618508182856182818518273289232105639464560629883156265968611016542495460333251631219432804653089 : Int) * 384380586556106571796092912334139894268117259161917751903326062949640671630871539929372624625445056755612464947016327704452683443279964745 * 29714099091044732849940253570607729190740947334956464085589169495161835064276099699456555879824651225648956424102782564518457524541087498008350817689389643071488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) = N3.frac (116954696711117078081298375265954564747981774643058729960244321417618508182856182818518273289232105639464560629883156265968611016542495460333251631219432804653089) (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1230380230267 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((116954696711117078081298375265954564747981774643058729960244321417618508182856182818518273289232105639464560629883156265968611016542495460333251631219432804653089 : Int) * 1230380230267 + (1 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) * (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) = (116954696711962339930117972063371471007976667888586006239844241091508621306180672536076580232194698188617313663206788599484070344680040691165035628429958490167329 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 * 1230380230267 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) / q11EdgeS005G005082F00LogDown)) = N3.frac (116954696711962339930117972063371471007976667888586006239844241091508621306180672536076580232194698188617313663206788599484070344680040691165035628429958490167329) (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((116954696711962339930117972063371471007976667888586006239844241091508621306180672536076580232194698188617313663206788599484070344680040691165035628429958490167329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080) * (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Int) = (148648431516696611081908259527942185843476605132309201834629805391021760076714546311858282717009093265243250801466310608285508332190032911319216190007343177454988631976587768913 : Int) * 1039993468186565649747908874971270521675933156723476242995620932330664227249663489480979455793862792897713474843597389758146013358938062430292278619128637507502080 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) / q11EdgeS005G005082F00LogDown)) + ((q11EdgeS005G005082F00LogK : Rat) * L2.hi)) = N3.frac (148648431516696611081908259527942185843476605132309201834629805391021760076714546311858282717009093265243250801466310608285508332190032911319216190007343177454988631976587768913) (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1647894708612 : Int) * 99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 ≤ (148648431516615978582633458892080263211536895197310208977843010497427688506608249925213733833061887665997105316398091355985868964019021356526193580734566766620981887855202454447 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (148648431516615978582633458892080263211536895197310208977843010497427688506608249925213733833061887665997105316398091355985868964019021356526193580734566766620981887855202454447 : Int) * 1099511627776 < ((1647894708612 : Int)+1) * 99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogK : Rat) * L2.lo))) = N3.frac (1647894708612) 1099511627776 := root129_rdn_cert (1647894708612 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1647894708614 : Int)-1) * 99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 < (148648431516696611081908259527942185843476605132309201834629805391021760076714546311858282717009093265243250801466310608285508332190032911319216190007343177454988631976587768913 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (148648431516696611081908259527942185843476605132309201834629805391021760076714546311858282717009093265243250801466310608285508332190032911319216190007343177454988631976587768913 : Int) * 1099511627776 ≤ (1647894708614 : Int) * 99181505983978810286322486397864391486733737633082985210001080735269949650732373188112207011591223993083331570014704681219674430745893710164287435448516608000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) / q11EdgeS005G005082F00LogDown)) + ((q11EdgeS005G005082F00LogK : Rat) * L2.hi))) = N3.frac (1647894708614) 1099511627776 := root129_rup_cert (1647894708614 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082F00LogPositive.lo = N3.frac (411973677153) (274877906944) := by simp only [q11EdgeS005G005082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082F00LogPositive.hi = N3.frac (823947354307) (549755813888) := by simp only [q11EdgeS005G005082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1647894708612 : Int) * 274877906944 = (411973677153 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogK : Rat) * L2.lo))) = q11EdgeS005G005082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1647894708614 : Int) * 549755813888 = (823947354307 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F00LogY * q11EdgeS005G005082F00LogP6) / ((1 : Rat) - (q11EdgeS005G005082F00LogY ^ 2))))) + ((q11EdgeS005G005082F00LogUp - q11EdgeS005G005082F00LogDown) / q11EdgeS005G005082F00LogDown)) + ((q11EdgeS005G005082F00LogK : Rat) * L2.hi))) = q11EdgeS005G005082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082F00LogValue : QI := ⟨((411973677153 : Rat) / 274877906944), ((823947354307 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082F00LogValue_exact : logI q11EdgeS005G005082F00LogArgument = q11EdgeS005G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082F00LogArgument q11EdgeS005G005082F00LogK q11EdgeS005G005082F00LogPositive q11EdgeS005G005082F00LogValue q11EdgeS005G005082F00LogK_exact q11EdgeS005G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00LogArgument = N3.frac (568480947918812634201615574757872352376201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (568480947918812634201615574757872352376201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F00LogPositive.lo = N3.frac (411973677153) (274877906944) := by simp only [q11EdgeS005G005082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082F00LogPositive.hi = N3.frac (823947354307) (549755813888) := by simp only [q11EdgeS005G005082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082F00LogValue.lo = N3.frac (411973677153) (274877906944) := by simp only [q11EdgeS005G005082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082F00LogValue.hi = N3.frac (823947354307) (549755813888) := by simp only [q11EdgeS005G005082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (411973677153 : Int) * 274877906944 = (411973677153 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F00LogPositive.lo = q11EdgeS005G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (823947354307 : Int) * 549755813888 = (823947354307 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082F00LogPositive.hi = q11EdgeS005G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082F00AtanMagnitude : Rat := ((211993418031497794367 : Rat) / 134993853490000000000)
def q11EdgeS005G005082F00AtanReduced : Rat := ((134993853490000000000 : Rat) / 211993418031497794367)
def q11EdgeS005G005082F00AtanRatio : Rat := ((-96004840134493383101 : Rat) / 1252955232595991177468)
def q11EdgeS005G005082F00AtanDown : Rat := ((-84247573501 : Rat) / 1099511627776)
def q11EdgeS005G005082F00AtanUp : Rat := ((-21061893375 : Rat) / 274877906944)
def q11EdgeS005G005082F00AtanIndex : Nat := 3
theorem q11EdgeS005G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082F00AtanArgument = q11EdgeS005G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082F00AtanArgument = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 134993853490000000000 ≤ (211993418031497794367 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082F00AtanMagnitude = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211993418031497794367 : Int) * 134993853490000000000 = (211993418031497794367 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F00AtanArgument = q11EdgeS005G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082F00AtanMagnitude = q11EdgeS005G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G005082F00AtanMagnitude = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 134993853490000000000 < (211993418031497794367 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 134993853490000000000 * (211993418031497794367 : Int) = (134993853490000000000 : Int) * 1 * (211993418031497794367 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082F00AtanMagnitude) = N3.frac (134993853490000000000) (211993418031497794367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082F00AtanReduced = N3.frac (134993853490000000000) (211993418031497794367) := by simp only [q11EdgeS005G005082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (134993853490000000000 : Int) * 211993418031497794367 = (134993853490000000000 : Int) * 211993418031497794367 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082F00AtanMagnitude) = q11EdgeS005G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082F00AtanIndex_exact : atIdx q11EdgeS005G005082F00AtanReduced = q11EdgeS005G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G005082F00AtanReduced = N3.frac (134993853490000000000) (211993418031497794367) := by simp only [q11EdgeS005G005082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (211993418031497794367 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 211993418031497794367 ≤ (134993853490000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (211993418031497794367 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 211993418031497794367 ≤ (134993853490000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (211993418031497794367 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 211993418031497794367 ≤ (134993853490000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082F00AtanIndex]
theorem q11EdgeS005G005082F00AtanRatio_exact : (q11EdgeS005G005082F00AtanReduced - (q11EdgeS005G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082F00AtanReduced * ((q11EdgeS005G005082F00AtanIndex : Rat) / 4)) = q11EdgeS005G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G005082F00AtanReduced = N3.frac (134993853490000000000) (211993418031497794367) := by simp only [q11EdgeS005G005082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (847973672125991177468 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((134993853490000000000 : Int) * 4 - (3 : Int) * 211993418031497794367) * (847973672125991177468 : Int) = (-96004840134493383101 : Int) * 211993418031497794367 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082F00AtanReduced - ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-96004840134493383101) (847973672125991177468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134993853490000000000 : Int) * (3 : Int) * (211993418031497794367 : Int) = (101245390117500000000 : Int) * 211993418031497794367 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F00AtanReduced * ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (101245390117500000000) (211993418031497794367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 211993418031497794367 + (101245390117500000000 : Int) * 1) * (211993418031497794367 : Int) = (313238808148997794367 : Int) * 1 * 211993418031497794367 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082F00AtanReduced * ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (313238808148997794367) (211993418031497794367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (847973672125991177468 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (211993418031497794367 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1252955232595991177468 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (313238808148997794367 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-96004840134493383101 : Int) * 211993418031497794367 * (1252955232595991177468 : Int) = (-96004840134493383101 : Int) * 847973672125991177468 * (313238808148997794367 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082F00AtanReduced - ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F00AtanReduced * ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-96004840134493383101) (1252955232595991177468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082F00AtanRatio = N3.frac (-96004840134493383101) (1252955232595991177468) := by simp only [q11EdgeS005G005082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1252955232595991177468 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1252955232595991177468 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-96004840134493383101 : Int) * 1252955232595991177468 = (-96004840134493383101 : Int) * 1252955232595991177468 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082F00AtanReduced - ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F00AtanReduced * ((q11EdgeS005G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082F00AtanDown_exact : rdn q11EdgeS005G005082F00AtanRatio = q11EdgeS005G005082F00AtanDown := by
  have hBridge1 : q11EdgeS005G005082F00AtanRatio = N3.frac (-96004840134493383101) (1252955232595991177468) := by simp only [q11EdgeS005G005082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1252955232595991177468 : Nat) := by decide +kernel
  have hInt3 : (-84247573501 : Int) * 1252955232595991177468 ≤ (-96004840134493383101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-96004840134493383101 : Int) * 1099511627776 < ((-84247573501 : Int)+1) * 1252955232595991177468 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082F00AtanRatio) = N3.frac (-84247573501) 1099511627776 := root129_rdn_cert (-84247573501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84247573501 : Int) * 1099511627776 = (-84247573501 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082F00AtanRatio) = q11EdgeS005G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082F00AtanUp_exact : rup q11EdgeS005G005082F00AtanRatio = q11EdgeS005G005082F00AtanUp := by
  have hBridge1 : q11EdgeS005G005082F00AtanRatio = N3.frac (-96004840134493383101) (1252955232595991177468) := by simp only [q11EdgeS005G005082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1252955232595991177468 : Nat) := by decide +kernel
  have hInt3 : ((-84247573500 : Int)-1) * 1252955232595991177468 < (-96004840134493383101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-96004840134493383101 : Int) * 1099511627776 ≤ (-84247573500 : Int) * 1252955232595991177468 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082F00AtanRatio) = N3.frac (-84247573500) 1099511627776 := root129_rup_cert (-84247573500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F00AtanUp = N3.frac (-21061893375) (274877906944) := by simp only [q11EdgeS005G005082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84247573500 : Int) * 274877906944 = (-21061893375 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082F00AtanRatio) = q11EdgeS005G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082F00AtanH0 : Rat := ((1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G005082F00AtanH1 : Rat := ((351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G005082F00AtanH2 : Rat := ((174187657194376502583077737568991950279431254629991720035123294681006606299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G005082F00AtanH3 : Rat := ((144031134497684242026519555545285081519161070257135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082F00AtanH4 : Rat := ((13234305132993663345194927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F00AtanP1 : Rat := ((7097653640806397397001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082F00AtanP2 : Rat := ((50376687204852308440871622229169988403794001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082F00AtanP3 : Rat := ((357556277351285042099281678270938139258157168749382477319019191001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082F00AtanP4 : Rat := ((2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082F00AtanP5 : Rat := ((18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082F00AtanP6 : Rat := ((127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082F00AtanH6_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 6 0 = q11EdgeS005G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082F00AtanH5_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 5 1 = q11EdgeS005G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7097653640806397397001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH6)) = q11EdgeS005G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 5 0 q11EdgeS005G005082F00AtanH6 q11EdgeS005G005082F00AtanH5 q11EdgeS005G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3417a2de5fbd769 : q11EdgeS005G005082F00AtanH4 = N3.frac (13234305132993663345194927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanH4_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 4 2 = q11EdgeS005G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH4 = N3.frac (13234305132993663345194927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3417a2de5fbd769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7097653640806397397001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7097653640806397397001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH5) = N3.frac (-7097653640806397397001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7097653640806397397001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234305132993663345194927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH5)) = N3.frac (13234305132993663345194927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234305132993663345194927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234305132993663345194927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH5)) = q11EdgeS005G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 4 1 q11EdgeS005G005082F00AtanH5 q11EdgeS005G005082F00AtanH4 q11EdgeS005G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f62c86838e626eaa : q11EdgeS005G005082F00AtanH3 = N3.frac (144031134497684242026519555545285081519161070257135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanH3_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 3 3 = q11EdgeS005G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH3 = N3.frac (144031134497684242026519555545285081519161070257135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f62c86838e626eaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH4 = N3.frac (13234305132993663345194927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3417a2de5fbd769
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7097653640806397397001 : Int) * (13234305132993663345194927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93932514010735267949320413375276775253750213927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH4) = N3.frac (-93932514010735267949320413375276775253750213927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93932514010735267949320413375276775253750213927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144031134497684242026519555545285081519161070257135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH4)) = N3.frac (144031134497684242026519555545285081519161070257135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144031134497684242026519555545285081519161070257135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144031134497684242026519555545285081519161070257135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH4)) = q11EdgeS005G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 3 2 q11EdgeS005G005082F00AtanH4 q11EdgeS005G005082F00AtanH3 q11EdgeS005G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0e66385195edcea : q11EdgeS005G005082F00AtanH2 = N3.frac (174187657194376502583077737568991950279431254629991720035123294681006606299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanH2_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 2 4 = q11EdgeS005G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH2 = N3.frac (174187657194376502583077737568991950279431254629991720035123294681006606299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0e66385195edcea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH3 = N3.frac (144031134497684242026519555545285081519161070257135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f62c86838e626eaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7097653640806397397001 : Int) * (144031134497684242026519555545285081519161070257135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-146040443736709209133743000911396557497930232138911363783143849392550305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH3) = N3.frac (-146040443736709209133743000911396557497930232138911363783143849392550305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-146040443736709209133743000911396557497930232138911363783143849392550305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174187657194376502583077737568991950279431254629991720035123294681006606299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH3)) = N3.frac (174187657194376502583077737568991950279431254629991720035123294681006606299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174187657194376502583077737568991950279431254629991720035123294681006606299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174187657194376502583077737568991950279431254629991720035123294681006606299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH3)) = q11EdgeS005G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 2 3 q11EdgeS005G005082F00AtanH3 q11EdgeS005G005082F00AtanH2 q11EdgeS005G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c34b6a8a9856d79c : q11EdgeS005G005082F00AtanH1 = N3.frac (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanH1_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 1 5 = q11EdgeS005G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH1 = N3.frac (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c34b6a8a9856d79c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH2 = N3.frac (174187657194376502583077737568991950279431254629991720035123294681006606299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0e66385195edcea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7097653640806397397001 : Int) * (174187657194376502583077737568991950279431254629991720035123294681006606299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1236323659269203044440498828837672507358371555911183363201502732763945343187007074313998410309299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH2) = N3.frac (-1236323659269203044440498828837672507358371555911183363201502732763945343187007074313998410309299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1236323659269203044440498828837672507358371555911183363201502732763945343187007074313998410309299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH2)) = N3.frac (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH2)) = q11EdgeS005G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 1 4 q11EdgeS005G005082F00AtanH2 q11EdgeS005G005082F00AtanH1 q11EdgeS005G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1e1a7c8f8030b6f : q11EdgeS005G005082F00AtanH0 = N3.frac (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanH0_exact : hsum (-q11EdgeS005G005082F00AtanDown ^ 2) 0 6 = q11EdgeS005G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge8 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (-7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F00AtanH0 = N3.frac (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e1a7c8f8030b6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F00AtanH1 = N3.frac (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c34b6a8a9856d79c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7097653640806397397001 : Int) * (351201537267680960550738082689138426402087874632936523678060362557902309410618683679474745934225741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2492706869644759429487050177637026897886493832294334457068195751483664716051930699321201936756237967322622685498730402741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH1) = N3.frac (-2492706869644759429487050177637026897886493832294334457068195751483664716051930699321201936756237967322622685498730402741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2492706869644759429487050177637026897886493832294334457068195751483664716051930699321201936756237967322622685498730402741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH1)) = N3.frac (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F00AtanDown ^ 2)) * q11EdgeS005G005082F00AtanH1)) = q11EdgeS005G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F00AtanDown ^ 2) 0 5 q11EdgeS005G005082F00AtanH1 q11EdgeS005G005082F00AtanH0 q11EdgeS005G005082F00AtanH1_exact hBridge33
theorem q11EdgeS005G005082F00AtanP0_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1dc9e6caa619a028 : q11EdgeS005G005082F00AtanP1 = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP1_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP1 = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1dc9e6caa619a028
  have hBridge2 : q11EdgeS005G005082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP0 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7097653640806397397001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7097653640806397397001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP0 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 0 q11EdgeS005G005082F00AtanP0 q11EdgeS005G005082F00AtanP1 q11EdgeS005G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38ed83fe951c504b : q11EdgeS005G005082F00AtanP2 = N3.frac (50376687204852308440871622229169988403794001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP2_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP2 = N3.frac (50376687204852308440871622229169988403794001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38ed83fe951c504b
  have hBridge2 : q11EdgeS005G005082F00AtanP1 = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1dc9e6caa619a028
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7097653640806397397001 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50376687204852308440871622229169988403794001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP1 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (50376687204852308440871622229169988403794001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50376687204852308440871622229169988403794001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50376687204852308440871622229169988403794001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP1 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 1 q11EdgeS005G005082F00AtanP1 q11EdgeS005G005082F00AtanP2 q11EdgeS005G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e2f57de68d2581b : q11EdgeS005G005082F00AtanP3 = N3.frac (357556277351285042099281678270938139258157168749382477319019191001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP3_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP3 = N3.frac (357556277351285042099281678270938139258157168749382477319019191001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e2f57de68d2581b
  have hBridge2 : q11EdgeS005G005082F00AtanP2 = N3.frac (50376687204852308440871622229169988403794001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38ed83fe951c504b
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50376687204852308440871622229169988403794001 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (357556277351285042099281678270938139258157168749382477319019191001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP2 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (357556277351285042099281678270938139258157168749382477319019191001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357556277351285042099281678270938139258157168749382477319019191001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (357556277351285042099281678270938139258157168749382477319019191001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP2 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 2 q11EdgeS005G005082F00AtanP2 q11EdgeS005G005082F00AtanP3 q11EdgeS005G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_997d466e83c4999a : q11EdgeS005G005082F00AtanP4 = N3.frac (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP4_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP4 = N3.frac (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_997d466e83c4999a
  have hBridge2 : q11EdgeS005G005082F00AtanP3 = N3.frac (357556277351285042099281678270938139258157168749382477319019191001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e2f57de68d2581b
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357556277351285042099281678270938139258157168749382477319019191001 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP3 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP3 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 3 q11EdgeS005G005082F00AtanP3 q11EdgeS005G005082F00AtanP4 q11EdgeS005G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc3e1c315e4dea44 : q11EdgeS005G005082F00AtanP5 = N3.frac (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP5_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP5 = N3.frac (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc3e1c315e4dea44
  have hBridge2 : q11EdgeS005G005082F00AtanP4 = N3.frac (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_997d466e83c4999a
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2537810613735530289070963713996280436290061386390221177931203934474320890333571243588001 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP4 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP4 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 4 q11EdgeS005G005082F00AtanP4 q11EdgeS005G005082F00AtanP5 q11EdgeS005G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d41ba2f02c885c4 : q11EdgeS005G005082F00AtanP6 = N3.frac (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanP6_exact : (q11EdgeS005G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G005082F00AtanP6 = N3.frac (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d41ba2f02c885c4
  have hBridge2 : q11EdgeS005G005082F00AtanP5 = N3.frac (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc3e1c315e4dea44
  have hBridge3 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84247573501 : Int) * (-84247573501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7097653640806397397001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F00AtanDown ^ 2) = (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanDown) := pow_two q11EdgeS005G005082F00AtanDown
  have hBridge10 : (q11EdgeS005G005082F00AtanDown ^ 2) = N3.frac (7097653640806397397001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18012500742257104426552619705088837002632066270156325923340072920628372072818294884493890591407390518076985001 : Int) * (7097653640806397397001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F00AtanP5 * (q11EdgeS005G005082F00AtanDown ^ 2)) = N3.frac (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F00AtanP5 * (q11EdgeS005G005082F00AtanDown ^ 2)) = q11EdgeS005G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F00AtanDown ^ 2) 5 q11EdgeS005G005082F00AtanP5 q11EdgeS005G005082F00AtanP6 q11EdgeS005G005082F00AtanP5_exact hBridge19
def q11EdgeS005G005082F00AtanSeries : QI := ⟨((-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319 : Rat) / (495 * 2 ^ 520)), ((-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS005G005082F00AtanShifted : QI := ⟨((91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449 : Rat) / (47206878662109375 * 2 ^ 520)), ((91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS005G005082F00AtanPositive : QI := ⟨((162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Rat) / (47206878662109375 * 2 ^ 520)), ((162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS005G005082F00AtanValue : QI := ⟨((1103655152771 : Rat) / 1099511627776), ((1103655152773 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_52f097818fd7402f : q11EdgeS005G005082F00AtanSeries.lo = N3.frac (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5b9fbba013168a4 : q11EdgeS005G005082F00AtanSeries.hi = N3.frac (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanSeries_exact : atser q11EdgeS005G005082F00AtanRatio = q11EdgeS005G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082F00AtanRatio q11EdgeS005G005082F00AtanDown q11EdgeS005G005082F00AtanUp q11EdgeS005G005082F00AtanH0 q11EdgeS005G005082F00AtanP6 q11EdgeS005G005082F00AtanSeries
    q11EdgeS005G005082F00AtanDown_exact q11EdgeS005G005082F00AtanUp_exact q11EdgeS005G005082F00AtanH0_exact q11EdgeS005G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00AtanDown = N3.frac (-84247573501) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F00AtanUp = N3.frac (-21061893375) (274877906944) := by simp only [q11EdgeS005G005082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F00AtanH0 = N3.frac (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e1a7c8f8030b6f
  have hBridge7 : q11EdgeS005G005082F00AtanP6 = N3.frac (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d41ba2f02c885c4
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-84247573501 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-84247573501 : Int) * (1275720982783374992450192939963853850895317873618171304394108185736136908182284460642353247936911988593449447441011278818379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-107476397263810340237292949791236057586525187214405915776151673649150953963885898404056796929171069369994705930414434074021389232174879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) = N3.frac (-107476397263810340237292949791236057586525187214405915776151673649150953963885898404056796929171069369994705930414434074021389232174879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082F00AtanDown) = N3.frac (84247573501) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-84247573501) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (84247573501 : Int) * (127846491473309072761016023316430977793239273175481139284809221596898608804821362662310237934771525363728802563504223180932519382001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10770756687242575887123854431789748582629224447731164952936183469247312138928833514067958812874462526722628053399539262559520448356236343955501 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) = N3.frac (10770756687242575887123854431789748582629224447731164952936183469247312138928833514067958812874462526722628053399539262559520448356236343955501) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10770756687242575887123854431789748582629224447731164952936183469247312138928833514067958812874462526722628053399539262559520448356236343955501 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (828519745172505837471065725522288352509940342133166534841244882249793241456064116466766062528804809747894465646118404812270803719710487996577 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat)) = N3.frac (828519745172505837471065725522288352509940342133166534841244882249793241456064116466766062528804809747894465646118404812270803719710487996577) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt33 : ((-107476397263810340237292949791236057586525187214405915776151673649150953963885898404056796929171069369994705930414434074021389232174879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (828519745172505837471065725522288352509940342133166534841244882249793241456064116466766062528804809747894465646118404812270803719710487996577 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) - (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat))) = N3.frac (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt38 : ((-107476397263810340237292949791236057586525187214405915776151673649150953963885898404056796929171069369994705930414434074021389232174879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (828519745172505837471065725522288352509940342133166534841244882249793241456064116466766062528804809747894465646118404812270803719710487996577 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-129930991651378993865413035105781242316208468409767831457667506337615773312040243430018675031111604517071075634040457088406226320123979391013328409048715047089 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) + (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat))) = N3.frac (-129930991651378993865413035105781242316208468409767831457667506337615773312040243430018675031111604517071075634040457088406226320123979391013328409048715047089) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-21061893375 : Int) * 1099511627776 - (-84247573501 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082F00AtanUp - q11EdgeS005G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt48 : ((-129930991651378993865413035105781242316208468409767831457667506337615773312040243430018675031111604517071075634040457088406226320123979391013328409048715047089 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) + (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F00AtanUp - q11EdgeS005G005082F00AtanDown)) = N3.frac (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082F00AtanSeries.lo = N3.frac (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52f097818fd7402f
  have hBridge53 : q11EdgeS005G005082F00AtanSeries.hi = N3.frac (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5b9fbba013168a4
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt56 : (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) - (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat))) = q11EdgeS005G005082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt60 : (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082F00AtanDown * q11EdgeS005G005082F00AtanH0) + (((-q11EdgeS005G005082F00AtanDown) * q11EdgeS005G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F00AtanUp - q11EdgeS005G005082F00AtanDown)) = q11EdgeS005G005082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c2a1c7ceaf6069e3 : q11EdgeS005G005082F00AtanShifted.lo = N3.frac (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d0594db9be89003 : q11EdgeS005G005082F00AtanShifted.hi = N3.frac (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanShifted_exact : atanS q11EdgeS005G005082F00AtanReduced = q11EdgeS005G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082F00AtanReduced q11EdgeS005G005082F00AtanRatio q11EdgeS005G005082F00AtanIndex q11EdgeS005G005082F00AtanSeries q11EdgeS005G005082F00AtanShifted
    q11EdgeS005G005082F00AtanIndex_exact q11EdgeS005G005082F00AtanRatio_exact q11EdgeS005G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F00AtanSeries.lo = N3.frac (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52f097818fd7402f
  have hBridge9 : q11EdgeS005G005082F00AtanSeries.hi = N3.frac (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5b9fbba013168a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt12 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt13 : ((643501108793284386802 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-129930991651379814099960755886560338671276735475236816298606218172485266144473670725327716534586906615472979150802107503927215977344743539109010922431831658319 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082F00AtanSeries.lo) = N3.frac (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt17 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt18 : ((643501108793284386803 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-129930991649833728333006618951247351687460851088422275377048345617940490617025684419302891049152052996054647108316342757501130041790732643052080707822101409969 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082F00AtanSeries.hi) = N3.frac (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082F00AtanShifted.lo = N3.frac (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2a1c7ceaf6069e3
  have hBridge21 : q11EdgeS005G005082F00AtanShifted.hi = N3.frac (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d0594db9be89003
  have hInt22 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt23 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt24 : (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082F00AtanSeries.lo) = q11EdgeS005G005082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt27 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt28 : (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082F00AtanSeries.hi) = q11EdgeS005G005082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4fe764db6ce4c8f2 : q11EdgeS005G005082F00AtanPositive.lo = N3.frac (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bb07c55a5bbdaba : q11EdgeS005G005082F00AtanPositive.hi = N3.frac (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F00AtanPositive_exact : atanP q11EdgeS005G005082F00AtanMagnitude = q11EdgeS005G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082F00AtanMagnitude q11EdgeS005G005082F00AtanReduced q11EdgeS005G005082F00AtanShifted q11EdgeS005G005082F00AtanPositive
    q11EdgeS005G005082F00AtanReduced_exact q11EdgeS005G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00AtanMagnitude = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 134993853490000000000 < (211993418031497794367 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G005082F00AtanShifted.lo = N3.frac (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2a1c7ceaf6069e3
  have hBridge24 : q11EdgeS005G005082F00AtanShifted.hi = N3.frac (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d0594db9be89003
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt32 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt33 : ((157079632679489661923 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (91877124077723044145852871991680988107633338430621563222633404754376487208001986774176809250376067978825377317018553537081045794066365578748726565648526284876168857501153311 : Int) * 100000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Int) * 100000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F00AtanShifted.hi) = N3.frac (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt42 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt43 : ((314159265358979323847 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (91877124077575597917000297227792122361299843783158033088162268871872000779142932589055916971387632854206974306311702078647611615463822471866524616849425397797539166186260449 : Int) * 200000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Int) * 200000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F00AtanShifted.lo) = N3.frac (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082F00AtanPositive.lo = N3.frac (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe764db6ce4c8f2
  have hBridge46 : q11EdgeS005G005082F00AtanPositive.hi = N3.frac (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb07c55a5bbdaba
  have hInt47 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt48 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt49 : (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F00AtanShifted.hi) = q11EdgeS005G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt52 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt53 : (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F00AtanShifted.lo) = q11EdgeS005G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082F00AtanValue_exact : atanI q11EdgeS005G005082F00AtanArgument = q11EdgeS005G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082F00AtanArgument q11EdgeS005G005082F00AtanMagnitude q11EdgeS005G005082F00AtanPositive q11EdgeS005G005082F00AtanValue
    q11EdgeS005G005082F00AtanMagnitude_exact q11EdgeS005G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00AtanArgument = N3.frac (211993418031497794367) (134993853490000000000) := by simp only [q11EdgeS005G005082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 134993853490000000000 ≤ (211993418031497794367 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F00AtanPositive.lo = N3.frac (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe764db6ce4c8f2
  have hBridge10 : q11EdgeS005G005082F00AtanPositive.hi = N3.frac (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb07c55a5bbdaba
  have hInt11 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt12 : (1103655152771 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) ≤ (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4535215601314800487065809241255231882114691488980609310572389186033012807284881002041283671327818235485228981860548359882141212077829193386832532741756678494710431087591424 rfl
  have hInt13 : (162643458103161537502201728314532181748734055129069937413496071362905019980840888529214464900172144674874368023617194753141253276919701403746919280270319255162126963731220449 : Int) * 1099511627776 < ((1103655152771 : Int)+1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157497619489544222078587080751710926152609089790151097768850533534725610114746509464680585898804437543483661882453675155074112986943497762752929582932355321505289568912408575 rfl
  have hBridge14 : (rdn q11EdgeS005G005082F00AtanPositive.lo) = N3.frac (1103655152771) 1099511627776 := root129_rdn_cert (1103655152771 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt16 : ((1103655152773 : Int)-1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) < (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4621224496367804613151443758245501952424606013635714715119112836943882820454840524398638972519323452956131251215481807398704628709951923493766512561027885468273363067600895 rfl
  have hInt17 : (162643458103308983731864467253875342607895814226498298338140826151805164945097057327939150293770736751826380382174707490469531909843815628203902500064526777021455465624483871 : Int) * 1099511627776 ≤ (1103655152773 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157411610594491217952501446234720656082299175265495992364303809883814740101576549942323230597612932326012759613098741707557549570311375032645995603113084114531726636932399104 rfl
  have hBridge18 : (rup q11EdgeS005G005082F00AtanPositive.hi) = N3.frac (1103655152773) 1099511627776 := root129_rup_cert (1103655152773 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082F00AtanValue.lo = N3.frac (1103655152771) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082F00AtanValue.hi = N3.frac (1103655152773) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1103655152771 : Int) * 1099511627776 = (1103655152771 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082F00AtanPositive.lo) = q11EdgeS005G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1103655152773 : Int) * 1099511627776 = (1103655152773 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082F00AtanPositive.hi) = q11EdgeS005G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082F00 : EV := ⟨⟨((762415828891 : Rat) / 1099511627776), ((762415828897 : Rat) / 1099511627776)⟩, ⟨((411973677153 : Rat) / 549755813888), ((823947354307 : Rat) / 1099511627776)⟩, ⟨((1103655152771 : Rat) / 1099511627776), ((1103655152773 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082F00AtU_exact : edge q11EdgeS005G005082F00U q11EdgeS005G005082Y = q11EdgeS005G005082F00 := by
  refine q11Edge082_exact q11EdgeS005G005082F00U q11EdgeS005G005082Y q11EdgeS005G005082F00LogArgument q11EdgeS005G005082F00AtanArgument q11EdgeS005G005082F00LogValue q11EdgeS005G005082F00AtanValue q11EdgeS005G005082F00
    q11EdgeS005G005082F00LogArgument_exact q11EdgeS005G005082F00AtanArgument_exact q11EdgeS005G005082F00LogValue_exact q11EdgeS005G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F00U = N3.frac (635980254094493383101) (356375797868763245000) := by simp only [q11EdgeS005G005082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (356375797868763245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (635980254094493383101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082F00LogValue.lo = N3.frac (411973677153) (274877906944) := by simp only [q11EdgeS005G005082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082F00LogValue.hi = N3.frac (823947354307) (549755813888) := by simp only [q11EdgeS005G005082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (411973677153 : Int) * (549755813888 : Int) = (411973677153 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) = N3.frac (411973677153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (823947354307 : Int) * (1099511627776 : Int) = (823947354307 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) = N3.frac (823947354307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082F00AtanValue.lo = N3.frac (1103655152771) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082F00AtanValue.hi = N3.frac (1103655152773) (1099511627776) := by simp only [q11EdgeS005G005082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((411973677153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137782136735 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (-137782136735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (39183933361465462713390989312000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (635980254094493383101 : Int) * (-137782136735 : Int) * (39183933361465462713390989312000 : Int) = (-17525343666081506184194944063047 : Int) * 356375797868763245000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (-17525343666081506184194944063047) (39183933361465462713390989312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (1103655152771 : Int) * (612248958772897854896734208 : Int) = (698374978109305975878703125 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.lo) = N3.frac (698374978109305975878703125) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (39183933361465462713390989312000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (39183933361465462713390989312000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-17525343666081506184194944063047 : Int) * 612248958772897854896734208 + (698374978109305975878703125 : Int) * 39183933361465462713390989312000) * (39183933361465462713390989312000 : Int) = (27170654932914076272042055936953 : Int) * 39183933361465462713390989312000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.lo)) = N3.frac (27170654932914076272042055936953) (39183933361465462713390989312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((823947354307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275564273469 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (-275564273469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (635980254094493383101 : Int) * (-275564273469 : Int) * (391839333614654627133909893120000 : Int) = (-175253436660179081587854947247369 : Int) * 356375797868763245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (-175253436660179081587854947247369) (391839333614654627133909893120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (1103655152773 : Int) * (612248958772897854896734208 : Int) = (698374978110571543255171875 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.hi) = N3.frac (698374978110571543255171875) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-175253436660179081587854947247369 : Int) * 612248958772897854896734208 + (698374978110571543255171875 : Int) * 391839333614654627133909893120000) * (391839333614654627133909893120000 : Int) = (271706549330586706095455052752631 : Int) * 391839333614654627133909893120000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.hi)) = N3.frac (271706549330586706095455052752631) (391839333614654627133909893120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (39183933361465462713390989312000 : Nat) := by decide +kernel
  have hInt79 : (762415828891 : Int) * 39183933361465462713390989312000 ≤ (27170654932914076272042055936953 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (27170654932914076272042055936953 : Int) * 1099511627776 < ((762415828891 : Int)+1) * 39183933361465462713390989312000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.lo))) = N3.frac (762415828891) 1099511627776 := root129_rdn_cert (762415828891 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (391839333614654627133909893120000 : Nat) := by decide +kernel
  have hInt83 : ((762415828897 : Int)-1) * 391839333614654627133909893120000 < (271706549330586706095455052752631 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (271706549330586706095455052752631 : Int) * 1099511627776 ≤ (762415828897 : Int) * 391839333614654627133909893120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.hi))) = N3.frac (762415828897) 1099511627776 := root129_rup_cert (762415828897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082F00.g.lo = N3.frac (762415828891) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (762415828891 : Int) * 1099511627776 = (762415828891 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.lo))) = q11EdgeS005G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082F00.g.hi = N3.frac (762415828897) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (762415828897 : Int) * 1099511627776 = (762415828897 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F00AtanValue.hi))) = q11EdgeS005G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082F00.l.lo = N3.frac (411973677153) (549755813888) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (411973677153 : Int) * 549755813888 = (411973677153 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.lo) = q11EdgeS005G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082F00.l.hi = N3.frac (823947354307) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (823947354307 : Int) * 1099511627776 = (823947354307 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F00LogValue.hi) = q11EdgeS005G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082F00.a.lo = N3.frac (1103655152771) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1103655152771 : Int) * 1099511627776 = (1103655152771 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082F00AtanValue.lo = q11EdgeS005G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082F00.a.hi = N3.frac (1103655152773) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1103655152773 : Int) * 1099511627776 = (1103655152773 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082F00AtanValue.hi = q11EdgeS005G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082F00_exact : edge (q11EdgeS005G005082X + frequencyEdge 0) q11EdgeS005G005082Y = q11EdgeS005G005082F00 := by
  rw [q11EdgeS005G005082F00U_exact]
  exact q11EdgeS005G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
