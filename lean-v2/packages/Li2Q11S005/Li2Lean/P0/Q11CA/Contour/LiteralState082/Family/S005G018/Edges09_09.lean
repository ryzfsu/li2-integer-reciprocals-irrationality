/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G018.Coordinates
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

def q11EdgeS005G018082F00U : Rat := ((19681023132678251408109 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082F00LogArgument : Rat := ((773305967862310023473272127727377841270955881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082F00AtanArgument : Rat := ((6560341044226083802703 : Rat) / 6548649532650000000000)
theorem q11EdgeS005G018082F00U_exact : q11EdgeS005G018082X + frequencyEdge 0 = q11EdgeS005G018082F00U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 2 + (1 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (19681023132678251408109 : Int) * 19719906039674818205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X + frequencyEdge 0) = N3.frac (19681023132678251408109) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082F00U = N3.frac (19681023132678251408109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19681023132678251408109 : Int) * 19719906039674818205000 = (19681023132678251408109 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X + frequencyEdge 0) = q11EdgeS005G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082F00LogArgument_exact : q11EdgeS005G018082F00U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082F00LogArgument := by
  have hBridge1 : q11EdgeS005G018082F00U = N3.frac (19681023132678251408109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19681023132678251408109 : Int) * (19681023132678251408109 : Int) * (388874694213603372713468659599799422025000000 : Int) = (387342671549016452729069627727377841270955881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00U * q11EdgeS005G018082F00U) = N3.frac (387342671549016452729069627727377841270955881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00U ^ 2) = (q11EdgeS005G018082F00U * q11EdgeS005G018082F00U) := pow_two q11EdgeS005G018082F00U
  have hBridge8 : (q11EdgeS005G018082F00U ^ 2) = N3.frac (387342671549016452729069627727377841270955881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((387342671549016452729069627727377841270955881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082F00U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082F00LogArgument = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 = (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082F00U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082F00AtanArgument_exact : q11EdgeS005G018082F00U / q11EdgeS005G018082Y = q11EdgeS005G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G018082F00U = N3.frac (19681023132678251408109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19681023132678251408109 : Int) * 3943981207934963641 * (6548649532650000000000 : Int) = (6560341044226083802703 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00U / q11EdgeS005G018082Y) = N3.frac (6560341044226083802703) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082F00AtanArgument = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6560341044226083802703 : Int) * 6548649532650000000000 = (6560341044226083802703 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F00U / q11EdgeS005G018082Y) = q11EdgeS005G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082F00LogK : Int := 1
def q11EdgeS005G018082F00LogDown : Rat := ((546614961159 : Rat) / 549755813888)
def q11EdgeS005G018082F00LogUp : Rat := ((1093229922319 : Rat) / 1099511627776)
def q11EdgeS005G018082F00LogY : Rat := ((-3140852729 : Rat) / 1096370775047)
theorem q11EdgeS005G018082F00LogK_exact : logRed q11EdgeS005G018082F00LogArgument = q11EdgeS005G018082F00LogK := by
  have hBridge1 : q11EdgeS005G018082F00LogArgument = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (96237323642084843748661173696132521305706521 : Int) * 773305967862310023473272127727377841270955881 + (-191375005396063247546408942738152615559258549 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082F00LogArgument.num = (773305967862310023473272127727377841270955881 : Int) ∧ q11EdgeS005G018082F00LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (96237323642084843748661173696132521305706521) (-191375005396063247546408942738152615559258549) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 773305967862310023473272127727377841270955881 := by decide +kernel
  have hInt6 : (773305967862310023473272127727377841270955881 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 773305967862310023473272127727377841270955881 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (773305967862310023473272127727377841270955881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F00LogArgument / pow2z (1 : Int)) = N3.frac (773305967862310023473272127727377841270955881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (777749388427206745426937319199598844050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (773305967862310023473272127727377841270955881 : Int) * 3 ≤ (4 : Int) * 777749388427206745426937319199598844050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (777749388427206745426937319199598844050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 777749388427206745426937319199598844050000000 ≤ (773305967862310023473272127727377841270955881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 773305967862310023473272127727377841270955881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G018082F00LogDown_exact : rdn (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK) = q11EdgeS005G018082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogArgument = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (773305967862310023473272127727377841270955881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK) = N3.frac (773305967862310023473272127727377841270955881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (777749388427206745426937319199598844050000000 : Nat) := by decide +kernel
  have hInt17 : (1093229922318 : Int) * 777749388427206745426937319199598844050000000 ≤ (773305967862310023473272127727377841270955881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (773305967862310023473272127727377841270955881 : Int) * 1099511627776 < ((1093229922318 : Int)+1) * 777749388427206745426937319199598844050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK)) = N3.frac (1093229922318) 1099511627776 := root129_rdn_cert (1093229922318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F00LogDown = N3.frac (546614961159) (549755813888) := by simp only [q11EdgeS005G018082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1093229922318 : Int) * 549755813888 = (546614961159 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK)) = q11EdgeS005G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F00LogUp_exact : rup (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK) = q11EdgeS005G018082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogArgument = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (773305967862310023473272127727377841270955881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (773305967862310023473272127727377841270955881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK) = N3.frac (773305967862310023473272127727377841270955881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (777749388427206745426937319199598844050000000 : Nat) := by decide +kernel
  have hInt17 : ((1093229922319 : Int)-1) * 777749388427206745426937319199598844050000000 < (773305967862310023473272127727377841270955881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (773305967862310023473272127727377841270955881 : Int) * 1099511627776 ≤ (1093229922319 : Int) * 777749388427206745426937319199598844050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK)) = N3.frac (1093229922319) 1099511627776 := root129_rup_cert (1093229922319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F00LogUp = N3.frac (1093229922319) (1099511627776) := by simp only [q11EdgeS005G018082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1093229922319 : Int) * 1099511627776 = (1093229922319 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082F00LogArgument / pow2z q11EdgeS005G018082F00LogK)) = q11EdgeS005G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F00LogY_exact : logCoordinate q11EdgeS005G018082F00LogDown = q11EdgeS005G018082F00LogY := by
  have hBridge1 : q11EdgeS005G018082F00LogDown = N3.frac (546614961159) (549755813888) := by simp only [q11EdgeS005G018082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((546614961159 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-3140852729 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082F00LogDown - (1 : Rat)) = N3.frac (-3140852729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((546614961159 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1096370775047 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F00LogDown + (1 : Rat)) = N3.frac (1096370775047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-3140852729 : Int) * 549755813888 * (1096370775047 : Int) = (-3140852729 : Int) * 549755813888 * (1096370775047 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082F00LogDown - (1 : Rat)) / (q11EdgeS005G018082F00LogDown + (1 : Rat))) = N3.frac (-3140852729) (1096370775047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082F00LogDown = ((q11EdgeS005G018082F00LogDown - (1 : Rat)) / (q11EdgeS005G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082F00LogDown = N3.frac (-3140852729) (1096370775047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-3140852729 : Int) * 1096370775047 = (-3140852729 : Int) * 1096370775047 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082F00LogDown = q11EdgeS005G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082F00LogH0 : Rat := ((1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596 : Rat) / 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255)
def q11EdgeS005G018082F00LogH1 : Rat := ((344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901 : Rat) / 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695)
def q11EdgeS005G018082F00LogH2 : Rat := ((171942185679593825450883131219528962591285322767826989656649105689790984096 : Rat) / 859705888695660410765055433424975762862779726047750723144437988878498837855)
def q11EdgeS005G018082F00LogH3 : Rat := ((143043381613999807272815147964122147802747989774735 : Rat) / 1001297279813663824030895367555987819318582802518933)
def q11EdgeS005G018082F00LogH4 : Rat := ((13222406424751541657101268 : Rat) / 119000858761338788307368691)
def q11EdgeS005G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F00LogP1 : Rat := ((9864955865266747441 : Rat) / 1202028876377159477852209)
def q11EdgeS005G018082F00LogP2 : Rat := ((97317354223660801690204537127280048481 : Rat) / 1444873419644536542613124628507918931195646179681)
def q11EdgeS005G018082F00LogP3 : Rat := ((960031404340944302608437222086242100805416735287662687121 : Rat) / 1736779573122546284373849360454496490631878234439900450796844421976765329)
def q11EdgeS005G018082F00LogP4 : Rat := ((9470667433093470878043020756748311802150970808241489440532527335325710407361 : Rat) / 2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761)
def q11EdgeS005G018082F00LogP5 : Rat := ((93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201 : Rat) / 2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049)
def q11EdgeS005G018082F00LogP6 : Rat := ((921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641 : Rat) / 3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241)
theorem q11EdgeS005G018082F00LogH6_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 6 0 = q11EdgeS005G018082F00LogH6 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082F00LogH5_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 5 1 = q11EdgeS005G018082F00LogH5 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1202028876377159477852209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH6)) = q11EdgeS005G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 5 0 q11EdgeS005G018082F00LogH6 q11EdgeS005G018082F00LogH5 q11EdgeS005G018082F00LogH6_exact hBridge32
theorem q11EdgeS005G018082F00LogH4_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 4 2 = q11EdgeS005G018082F00LogH4 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH4 = N3.frac (13222406424751541657101268) (119000858761338788307368691) := by simp only [q11EdgeS005G018082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13222317640148754256374299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (1 : Int) * (13222317640148754256374299 : Int) = (9864955865266747441 : Int) * 1202028876377159477852209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH5) = N3.frac (9864955865266747441) (13222317640148754256374299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13222317640148754256374299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119000858761338788307368691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13222317640148754256374299 + (9864955865266747441 : Int) * 9) * (119000858761338788307368691 : Int) = (13222406424751541657101268 : Int) * 9 * 13222317640148754256374299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH5)) = N3.frac (13222406424751541657101268) (119000858761338788307368691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119000858761338788307368691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119000858761338788307368691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13222406424751541657101268 : Int) * 119000858761338788307368691 = (13222406424751541657101268 : Int) * 119000858761338788307368691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH5)) = q11EdgeS005G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 4 1 q11EdgeS005G018082F00LogH5 q11EdgeS005G018082F00LogH4 q11EdgeS005G018082F00LogH5_exact hBridge32
theorem q11EdgeS005G018082F00LogH3_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 3 3 = q11EdgeS005G018082F00LogH3 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH3 = N3.frac (143043381613999807272815147964122147802747989774735) (1001297279813663824030895367555987819318582802518933) := by simp only [q11EdgeS005G018082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH4 = N3.frac (13222406424751541657101268) (119000858761338788307368691) := by simp only [q11EdgeS005G018082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119000858761338788307368691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (143042468544809117718699338222283974188368971788419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (13222406424751541657101268 : Int) * (143042468544809117718699338222283974188368971788419 : Int) = (130438455812793445115677405453373482716855188 : Int) * 1202028876377159477852209 * 119000858761338788307368691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH4) = N3.frac (130438455812793445115677405453373482716855188) (143042468544809117718699338222283974188368971788419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (143042468544809117718699338222283974188368971788419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1001297279813663824030895367555987819318582802518933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 143042468544809117718699338222283974188368971788419 + (130438455812793445115677405453373482716855188 : Int) * 7) * (1001297279813663824030895367555987819318582802518933 : Int) = (143043381613999807272815147964122147802747989774735 : Int) * 7 * 143042468544809117718699338222283974188368971788419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH4)) = N3.frac (143043381613999807272815147964122147802747989774735) (1001297279813663824030895367555987819318582802518933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1001297279813663824030895367555987819318582802518933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1001297279813663824030895367555987819318582802518933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (143043381613999807272815147964122147802747989774735 : Int) * 1001297279813663824030895367555987819318582802518933 = (143043381613999807272815147964122147802747989774735 : Int) * 1001297279813663824030895367555987819318582802518933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH4)) = q11EdgeS005G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 3 2 q11EdgeS005G018082F00LogH4 q11EdgeS005G018082F00LogH3 q11EdgeS005G018082F00LogH4_exact hBridge32
theorem q11EdgeS005G018082F00LogH2_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 2 4 = q11EdgeS005G018082F00LogH2 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH2 = N3.frac (171942185679593825450883131219528962591285322767826989656649105689790984096) (859705888695660410765055433424975762862779726047750723144437988878498837855) := by simp only [q11EdgeS005G018082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH3 = N3.frac (143043381613999807272815147964122147802747989774735) (1001297279813663824030895367555987819318582802518933) := by simp only [q11EdgeS005G018082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1001297279813663824030895367555987819318582802518933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (171941177739132082153011086684995152572555945209550144628887597775699767571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (143043381613999807272815147964122147802747989774735 : Int) * (171941177739132082153011086684995152572555945209550144628887597775699767571 : Int) = (201588092348659574408906906762003745875511655369005552301582818243305 : Int) * 1202028876377159477852209 * 1001297279813663824030895367555987819318582802518933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH3) = N3.frac (201588092348659574408906906762003745875511655369005552301582818243305) (171941177739132082153011086684995152572555945209550144628887597775699767571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (171941177739132082153011086684995152572555945209550144628887597775699767571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (859705888695660410765055433424975762862779726047750723144437988878498837855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 171941177739132082153011086684995152572555945209550144628887597775699767571 + (201588092348659574408906906762003745875511655369005552301582818243305 : Int) * 5) * (859705888695660410765055433424975762862779726047750723144437988878498837855 : Int) = (171942185679593825450883131219528962591285322767826989656649105689790984096 : Int) * 5 * 171941177739132082153011086684995152572555945209550144628887597775699767571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH3)) = N3.frac (171942185679593825450883131219528962591285322767826989656649105689790984096) (859705888695660410765055433424975762862779726047750723144437988878498837855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (859705888695660410765055433424975762862779726047750723144437988878498837855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (859705888695660410765055433424975762862779726047750723144437988878498837855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171942185679593825450883131219528962591285322767826989656649105689790984096 : Int) * 859705888695660410765055433424975762862779726047750723144437988878498837855 = (171942185679593825450883131219528962591285322767826989656649105689790984096 : Int) * 859705888695660410765055433424975762862779726047750723144437988878498837855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH3)) = q11EdgeS005G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 2 3 q11EdgeS005G018082F00LogH3 q11EdgeS005G018082F00LogH2 q11EdgeS005G018082F00LogH3_exact hBridge32
theorem q11EdgeS005G018082F00LogH1_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 1 5 = q11EdgeS005G018082F00LogH1 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH1 = N3.frac (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901) (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695) := by simp only [q11EdgeS005G018082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH2 = N3.frac (171942185679593825450883131219528962591285322767826989656649105689790984096) (859705888695660410765055433424975762862779726047750723144437988878498837855) := by simp only [q11EdgeS005G018082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (859705888695660410765055433424975762862779726047750723144437988878498837855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (171942185679593825450883131219528962591285322767826989656649105689790984096 : Int) * (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) = (1696202073106693257229454313612080588495142302723502983667831818043153056759647207872479698336 : Int) * 1202028876377159477852209 * 859705888695660410765055433424975762862779726047750723144437988878498837855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH2) = N3.frac (1696202073106693257229454313612080588495142302723502983667831818043153056759647207872479698336) (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 + (1696202073106693257229454313612080588495142302723502983667831818043153056759647207872479698336 : Int) * 3) * (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) = (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901 : Int) * 3 * 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH2)) = N3.frac (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901) (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901 : Int) * 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 = (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901 : Int) * 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH2)) = q11EdgeS005G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 1 4 q11EdgeS005G018082F00LogH2 q11EdgeS005G018082F00LogH1 q11EdgeS005G018082F00LogH2_exact hBridge32
theorem q11EdgeS005G018082F00LogH0_exact : hsum (q11EdgeS005G018082F00LogY ^ 2) 0 6 = q11EdgeS005G018082F00LogH0 := by
  have hBridge1 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge8 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F00LogH0 = N3.frac (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596) (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255) := by simp only [q11EdgeS005G018082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F00LogH1 = N3.frac (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901) (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695) := by simp only [q11EdgeS005G018082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9864955865266747441 : Int) * (344465464003297111265438053157883607649068148362113696238115524080577403819288990738759945127888901 : Int) * (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) = (3398136599501157498151297814286793538688921113285760606111228345648809435104436229589479568235482703864519147074052341 : Int) * 1202028876377159477852209 * 1033391303403672013716542471110709986705438959659432918205395568746278081998696693274656217944571695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH1) = N3.frac (3398136599501157498151297814286793538688921113285760606111228345648809435104436229589479568235482703864519147074052341) (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 + (3398136599501157498151297814286793538688921113285760606111228345648809435104436229589479568235482703864519147074052341 : Int) * 1) * (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) = (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596 : Int) * 1 * 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH1)) = N3.frac (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596) (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596 : Int) * 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 = (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596 : Int) * 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F00LogY ^ 2) * q11EdgeS005G018082F00LogH1)) = q11EdgeS005G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 0 5 q11EdgeS005G018082F00LogH1 q11EdgeS005G018082F00LogH0 q11EdgeS005G018082F00LogH1_exact hBridge32
theorem q11EdgeS005G018082F00LogP0_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F00LogP0 := by
  have hBridge1 : q11EdgeS005G018082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082F00LogP1_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F00LogP1 := by
  have hBridge1 : q11EdgeS005G018082F00LogP1 = N3.frac (9864955865266747441) (1202028876377159477852209) := by simp only [q11EdgeS005G018082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9864955865266747441 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP0 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9864955865266747441 : Int) * 1202028876377159477852209 = (9864955865266747441 : Int) * 1202028876377159477852209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP0 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 0 q11EdgeS005G018082F00LogP0 q11EdgeS005G018082F00LogP1 q11EdgeS005G018082F00LogP0_exact hBridge19
theorem q11EdgeS005G018082F00LogP2_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F00LogP2 := by
  have hBridge1 : q11EdgeS005G018082F00LogP2 = N3.frac (97317354223660801690204537127280048481) (1444873419644536542613124628507918931195646179681) := by simp only [q11EdgeS005G018082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP1 = N3.frac (9864955865266747441) (1202028876377159477852209) := by simp only [q11EdgeS005G018082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1444873419644536542613124628507918931195646179681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9864955865266747441 : Int) * (9864955865266747441 : Int) * (1444873419644536542613124628507918931195646179681 : Int) = (97317354223660801690204537127280048481 : Int) * 1202028876377159477852209 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP1 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (97317354223660801690204537127280048481) (1444873419644536542613124628507918931195646179681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1444873419644536542613124628507918931195646179681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1444873419644536542613124628507918931195646179681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (97317354223660801690204537127280048481 : Int) * 1444873419644536542613124628507918931195646179681 = (97317354223660801690204537127280048481 : Int) * 1444873419644536542613124628507918931195646179681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP1 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 1 q11EdgeS005G018082F00LogP1 q11EdgeS005G018082F00LogP2 q11EdgeS005G018082F00LogP1_exact hBridge19
theorem q11EdgeS005G018082F00LogP3_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F00LogP3 := by
  have hBridge1 : q11EdgeS005G018082F00LogP3 = N3.frac (960031404340944302608437222086242100805416735287662687121) (1736779573122546284373849360454496490631878234439900450796844421976765329) := by simp only [q11EdgeS005G018082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP2 = N3.frac (97317354223660801690204537127280048481) (1444873419644536542613124628507918931195646179681) := by simp only [q11EdgeS005G018082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (1444873419644536542613124628507918931195646179681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1736779573122546284373849360454496490631878234439900450796844421976765329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97317354223660801690204537127280048481 : Int) * (9864955865266747441 : Int) * (1736779573122546284373849360454496490631878234439900450796844421976765329 : Int) = (960031404340944302608437222086242100805416735287662687121 : Int) * 1444873419644536542613124628507918931195646179681 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP2 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (960031404340944302608437222086242100805416735287662687121) (1736779573122546284373849360454496490631878234439900450796844421976765329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736779573122546284373849360454496490631878234439900450796844421976765329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1736779573122546284373849360454496490631878234439900450796844421976765329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (960031404340944302608437222086242100805416735287662687121 : Int) * 1736779573122546284373849360454496490631878234439900450796844421976765329 = (960031404340944302608437222086242100805416735287662687121 : Int) * 1736779573122546284373849360454496490631878234439900450796844421976765329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP2 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 2 q11EdgeS005G018082F00LogP2 q11EdgeS005G018082F00LogP3 q11EdgeS005G018082F00LogP2_exact hBridge19
theorem q11EdgeS005G018082F00LogP4_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F00LogP4 := by
  have hBridge1 : q11EdgeS005G018082F00LogP4 = N3.frac (9470667433093470878043020756748311802150970808241489440532527335325710407361) (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761) := by simp only [q11EdgeS005G018082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP3 = N3.frac (960031404340944302608437222086242100805416735287662687121) (1736779573122546284373849360454496490631878234439900450796844421976765329) := by simp only [q11EdgeS005G018082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (1736779573122546284373849360454496490631878234439900450796844421976765329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (960031404340944302608437222086242100805416735287662687121 : Int) * (9864955865266747441 : Int) * (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 : Int) = (9470667433093470878043020756748311802150970808241489440532527335325710407361 : Int) * 1736779573122546284373849360454496490631878234439900450796844421976765329 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP3 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (9470667433093470878043020756748311802150970808241489440532527335325710407361) (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9470667433093470878043020756748311802150970808241489440532527335325710407361 : Int) * 2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 = (9470667433093470878043020756748311802150970808241489440532527335325710407361 : Int) * 2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP3 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 3 q11EdgeS005G018082F00LogP3 q11EdgeS005G018082F00LogP4 q11EdgeS005G018082F00LogP3_exact hBridge19
theorem q11EdgeS005G018082F00LogP5_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F00LogP5 := by
  have hBridge1 : q11EdgeS005G018082F00LogP5 = N3.frac (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201) (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049) := by simp only [q11EdgeS005G018082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP4 = N3.frac (9470667433093470878043020756748311802150970808241489440532527335325710407361) (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761) := by simp only [q11EdgeS005G018082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9470667433093470878043020756748311802150970808241489440532527335325710407361 : Int) * (9864955865266747441 : Int) * (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 : Int) = (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201 : Int) * 2087659198795296997407156507294363609505937292241278622637162765143996125249892309645770137261761 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP4 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201) (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201 : Int) * 2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 = (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201 : Int) * 2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP4 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 4 q11EdgeS005G018082F00LogP4 q11EdgeS005G018082F00LogP5 q11EdgeS005G018082F00LogP4_exact hBridge19
theorem q11EdgeS005G018082F00LogP6_exact : (q11EdgeS005G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F00LogP6 := by
  have hBridge1 : q11EdgeS005G018082F00LogP6 = N3.frac (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641) (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241) := by simp only [q11EdgeS005G018082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F00LogP5 = N3.frac (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201) (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049) := by simp only [q11EdgeS005G018082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge10 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge9.trans hBridge8
  have hInt11 : (2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93427716242086206933896919407126995716250434744499541351481043278184761912348118274935614313201 : Int) * (9864955865266747441 : Int) * (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 : Int) = (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641 : Int) * 2509426640986351857230494454567024453881369022653181518401339031423850123567060523294424707962526488153412113764705080049 * 1202028876377159477852209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F00LogP5 * (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641) (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641 : Int) * 3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 = (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641 : Int) * 3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F00LogP5 * (q11EdgeS005G018082F00LogY ^ 2)) = q11EdgeS005G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00LogY ^ 2) 5 q11EdgeS005G018082F00LogP5 q11EdgeS005G018082F00LogP6 q11EdgeS005G018082F00LogP5_exact hBridge19
def q11EdgeS005G018082F00LogPositive : QI := ⟨((755823666437 : Rat) / 1099511627776), ((755823666439 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F00LogPositive_exact : logPos q11EdgeS005G018082F00LogArgument q11EdgeS005G018082F00LogK = q11EdgeS005G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082F00LogArgument q11EdgeS005G018082F00LogK q11EdgeS005G018082F00LogDown q11EdgeS005G018082F00LogUp q11EdgeS005G018082F00LogY q11EdgeS005G018082F00LogH0 q11EdgeS005G018082F00LogP6 q11EdgeS005G018082F00LogPositive
    q11EdgeS005G018082F00LogDown_exact q11EdgeS005G018082F00LogUp_exact q11EdgeS005G018082F00LogY_exact q11EdgeS005G018082F00LogH0_exact q11EdgeS005G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00LogDown = N3.frac (546614961159) (549755813888) := by simp only [q11EdgeS005G018082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F00LogUp = N3.frac (1093229922319) (1099511627776) := by simp only [q11EdgeS005G018082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F00LogY = N3.frac (-3140852729) (1096370775047) := by simp only [q11EdgeS005G018082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082F00LogH0 = N3.frac (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596) (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255) := by simp only [q11EdgeS005G018082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F00LogP6 = N3.frac (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641) (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241) := by simp only [q11EdgeS005G018082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (546614961159 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1096370775047 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-3140852729 : Int) * 1 < (0 : Int) * 1096370775047 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082F00LogY) = N3.frac (3140852729) (1096370775047) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3140852729) (1096370775047))
  have hInt18 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-3140852729 : Int) * (1242169585424843670486592906308491391464816355134438137369268931783151459975130063466969819921018847118642860832676088676596 : Int) * (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) = (-3901471732262418866846192087691066502755275756507833185637945205126026099283221531970175360259570610433023216222677905492932545030484 : Int) * 1096370775047 * 1242166187288244169329094755010677104671277666213324851608662820554805811165694959030740230441450611635938996313529014624255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0) = N3.frac (-3901471732262418866846192087691066502755275756507833185637945205126026099283221531970175360259570610433023216222677905492932545030484) (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3901471732262418866846192087691066502755275756507833185637945205126026099283221531970175360259570610433023216222677905492932545030484 : Int) * (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) = (-7802943464524837733692384175382133005510551513015666371275890410252052198566443063940350720519141220866046432445355810985865090060968 : Int) * 1 * 1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) = N3.frac (-7802943464524837733692384175382133005510551513015666371275890410252052198566443063940350720519141220866046432445355810985865090060968) (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3307096408104839697350840914318023197950770639355643064823279552791321401589427549043426891108432016679249589352524041746092744124683026926449237574821252327 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3140852729 : Int) * (921660297320845691154200714611783238600488965310878292528335685804628843435313221663352897767394561431674339268641 : Int) * (3307096408104839697350840914318023197950770639355643064823279552791321401589427549043426891108432016679249589352524041746092744124683026926449237574821252327 : Int) = (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 1096370775047 * 3016403285615734095910118921046803357797977496745239421833597580129899317430567484001194960126856586042515890491996920378481348033829525936478241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) = N3.frac (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289) (3307096408104839697350840914318023197950770639355643064823279552791321401589427549043426891108432016679249589352524041746092744124683026926449237574821252327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1096370775047 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3140852729 : Int) * (-3140852729 : Int) * (1202028876377159477852209 : Int) = (9864955865266747441 : Int) * 1096370775047 * 1096370775047 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) = N3.frac (9864955865266747441) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082F00LogY ^ 2) = (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogY) := pow_two q11EdgeS005G018082F00LogY
  have hBridge39 : (q11EdgeS005G018082F00LogY ^ 2) = N3.frac (9864955865266747441) (1202028876377159477852209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1202028876377159477852209 - (9864955865266747441 : Int) * 1) * (1202028876377159477852209 : Int) = (1202019011421294211104768 : Int) * 1 * 1202028876377159477852209 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2)) = N3.frac (1202019011421294211104768) (1202028876377159477852209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3307096408104839697350840914318023197950770639355643064823279552791321401589427549043426891108432016679249589352524041746092744124683026926449237574821252327 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1202028876377159477852209 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3307069267026327120988731025078843793690135569283496413985613265721076809200402792546941544189981334977111124479358795517099205290851129183405829389186760704 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1202019011421294211104768 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 1202028876377159477852209 * (3307069267026327120988731025078843793690135569283496413985613265721076809200402792546941544189981334977111124479358795517099205290851129183405829389186760704 : Int) = (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 3307096408104839697350840914318023197950770639355643064823279552791321401589427549043426891108432016679249589352524041746092744124683026926449237574821252327 * (1202019011421294211104768 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))) = N3.frac (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289) (3307069267026327120988731025078843793690135569283496413985613265721076809200402792546941544189981334977111124479358795517099205290851129183405829389186760704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3307069267026327120988731025078843793690135569283496413985613265721076809200402792546941544189981334977111124479358795517099205290851129183405829389186760704 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * (1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 : Int) = (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 1 * 3307069267026327120988731025078843793690135569283496413985613265721076809200402792546941544189981334977111124479358795517099205290851129183405829389186760704 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2)))) = N3.frac (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289) (1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G018082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G018082F00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1093229922319 : Int) * 549755813888 - (546614961159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1093229922318 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (546614961159 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1093229922318 : Int) = (1 : Int) * 1099511627776 * (546614961159 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) / q11EdgeS005G018082F00LogDown) = N3.frac (1) (1093229922318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7802943464524837733692384175382133005510551513015666371275890410252052198566443063940350720519141220866046432445355810985865090060968 : Int) * 1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 - (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985) * (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) = (-1563214398234065658128416298089674536863614391893596624754780767063666724734167564327805306854039821862522004938715145328002961932639732684711740055206178589 : Int) * 1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 * 1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) = N3.frac (-1563214398234065658128416298089674536863614391893596624754780767063666724734167564327805306854039821862522004938715145328002961932639732684711740055206178589) (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1563214398234065658128416298089674536863614391893596624754780767063666724734167564327805306854039821862522004938715145328002961932639732684711740055206178589 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) * (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Int) = (17886196042644002677800108614852726548526834372336151135967049715192443612363513142677980245760853475551888509497627031652312842789122576330548227957358740154178035106954611 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogK : Rat) * L2.lo)) = N3.frac (17886196042644002677800108614852726548526834372336151135967049715192443612363513142677980245760853475551888509497627031652312842789122576330548227957358740154178035106954611) (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7802943464524837733692384175382133005510551513015666371275890410252052198566443063940350720519141220866046432445355810985865090060968 : Int) * 1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 + (2894799260051129577649562474302169560514803907431058418474483448587555063735917267231123868242779215492432495531182948971289 : Int) * 1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985) * (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) = (-1563214398234065658128416298088719253107797519132972269138261051108696839444715315049708727316005928691489152240528874451482844791527229961186449682045653219 : Int) * 1361874705494389219119118322557958644008706639066044333196975921310965529728312508770913578347216590034266633987875081575316651834964985 * 1653534633513163560494365512539421896845067784641748206992806632860538404600201396273470772094990667488555562239679397758549602645425564591702914694593380352 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) = N3.frac (-1563214398234065658128416298088719253107797519132972269138261051108696839444715315049708727316005928691489152240528874451482844791527229961186449682045653219) (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1093229922318 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1563214398234065658128416298088719253107797519132972269138261051108696839444715315049708727316005928691489152240528874451482844791527229961186449682045653219 : Int) * 1093229922318 + (1 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) * (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) = (-1563214397984499479084233547897291365161522897670021811365600298248232254564499148804741559723951017756294315469294113392414021926489696927569681687160082659 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 * 1093229922318 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) / q11EdgeS005G018082F00LogDown)) = N3.frac (-1563214397984499479084233547897291365161522897670021811365600298248232254564499148804741559723951017756294315469294113392414021926489696927569681687160082659) (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1563214397984499479084233547897291365161522897670021811365600298248232254564499148804741559723951017756294315469294113392414021926489696927569681687160082659 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080) * (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Int) = (17886196042667803163345936095619218930498542842088708835777899539457096143445998485652171204154820344380790789052479945706344272821442325818167889555997400021238789971133069 : Int) * 272833214529671987481570309569004612979436184465888454153813094421988836759033230385122677395673460135611667769547100630160684436495218157630980924607907758080 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) / q11EdgeS005G018082F00LogDown)) + ((q11EdgeS005G018082F00LogK : Rat) * L2.hi)) = N3.frac (17886196042667803163345936095619218930498542842088708835777899539457096143445998485652171204154820344380790789052479945706344272821442325818167889555997400021238789971133069) (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (755823666437 : Int) * 26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 ≤ (17886196042644002677800108614852726548526834372336151135967049715192443612363513142677980245760853475551888509497627031652312842789122576330548227957358740154178035106954611 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (17886196042644002677800108614852726548526834372336151135967049715192443612363513142677980245760853475551888509497627031652312842789122576330548227957358740154178035106954611 : Int) * 1099511627776 < ((755823666437 : Int)+1) * 26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogK : Rat) * L2.lo))) = N3.frac (755823666437) 1099511627776 := root129_rdn_cert (755823666437 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((755823666439 : Int)-1) * 26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 < (17886196042667803163345936095619218930498542842088708835777899539457096143445998485652171204154820344380790789052479945706344272821442325818167889555997400021238789971133069 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (17886196042667803163345936095619218930498542842088708835777899539457096143445998485652171204154820344380790789052479945706344272821442325818167889555997400021238789971133069 : Int) * 1099511627776 ≤ (755823666439 : Int) * 26019402935950468776852637249851666734641664930905194678670224611472018886473963774215953578536363614617506768183431685463016933106920066607568829022208000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) / q11EdgeS005G018082F00LogDown)) + ((q11EdgeS005G018082F00LogK : Rat) * L2.hi))) = N3.frac (755823666439) 1099511627776 := root129_rup_cert (755823666439 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082F00LogPositive.lo = N3.frac (755823666437) (1099511627776) := by simp only [q11EdgeS005G018082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082F00LogPositive.hi = N3.frac (755823666439) (1099511627776) := by simp only [q11EdgeS005G018082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (755823666437 : Int) * 1099511627776 = (755823666437 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogK : Rat) * L2.lo))) = q11EdgeS005G018082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (755823666439 : Int) * 1099511627776 = (755823666439 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082F00LogY * q11EdgeS005G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F00LogY) * q11EdgeS005G018082F00LogP6) / ((1 : Rat) - (q11EdgeS005G018082F00LogY ^ 2))))) + ((q11EdgeS005G018082F00LogUp - q11EdgeS005G018082F00LogDown) / q11EdgeS005G018082F00LogDown)) + ((q11EdgeS005G018082F00LogK : Rat) * L2.hi))) = q11EdgeS005G018082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082F00LogValue : QI := ⟨((755823666437 : Rat) / 1099511627776), ((755823666439 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F00LogValue_exact : logI q11EdgeS005G018082F00LogArgument = q11EdgeS005G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082F00LogArgument q11EdgeS005G018082F00LogK q11EdgeS005G018082F00LogPositive q11EdgeS005G018082F00LogValue q11EdgeS005G018082F00LogK_exact q11EdgeS005G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00LogArgument = N3.frac (773305967862310023473272127727377841270955881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (773305967862310023473272127727377841270955881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F00LogPositive.lo = N3.frac (755823666437) (1099511627776) := by simp only [q11EdgeS005G018082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082F00LogPositive.hi = N3.frac (755823666439) (1099511627776) := by simp only [q11EdgeS005G018082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082F00LogValue.lo = N3.frac (755823666437) (1099511627776) := by simp only [q11EdgeS005G018082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082F00LogValue.hi = N3.frac (755823666439) (1099511627776) := by simp only [q11EdgeS005G018082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (755823666437 : Int) * 1099511627776 = (755823666437 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F00LogPositive.lo = q11EdgeS005G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (755823666439 : Int) * 1099511627776 = (755823666439 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082F00LogPositive.hi = q11EdgeS005G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082F00AtanMagnitude : Rat := ((6560341044226083802703 : Rat) / 6548649532650000000000)
def q11EdgeS005G018082F00AtanReduced : Rat := ((6548649532650000000000 : Rat) / 6560341044226083802703)
def q11EdgeS005G018082F00AtanRatio : Rat := ((6513574997921748591891 : Rat) / 45887312774854335210812)
def q11EdgeS005G018082F00AtanDown : Rat := ((19509072921 : Rat) / 137438953472)
def q11EdgeS005G018082F00AtanUp : Rat := ((156072583369 : Rat) / 1099511627776)
def q11EdgeS005G018082F00AtanIndex : Nat := 3
theorem q11EdgeS005G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082F00AtanArgument = q11EdgeS005G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082F00AtanArgument = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 6548649532650000000000 ≤ (6560341044226083802703 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082F00AtanMagnitude = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6560341044226083802703 : Int) * 6548649532650000000000 = (6560341044226083802703 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F00AtanArgument = q11EdgeS005G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082F00AtanMagnitude = q11EdgeS005G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G018082F00AtanMagnitude = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 6548649532650000000000 < (6560341044226083802703 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 6548649532650000000000 * (6560341044226083802703 : Int) = (6548649532650000000000 : Int) * 1 * (6560341044226083802703 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082F00AtanMagnitude) = N3.frac (6548649532650000000000) (6560341044226083802703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082F00AtanReduced = N3.frac (6548649532650000000000) (6560341044226083802703) := by simp only [q11EdgeS005G018082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (6548649532650000000000 : Int) * 6560341044226083802703 = (6548649532650000000000 : Int) * 6560341044226083802703 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082F00AtanMagnitude) = q11EdgeS005G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082F00AtanIndex_exact : atIdx q11EdgeS005G018082F00AtanReduced = q11EdgeS005G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G018082F00AtanReduced = N3.frac (6548649532650000000000) (6560341044226083802703) := by simp only [q11EdgeS005G018082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6560341044226083802703 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6560341044226083802703 ≤ (6548649532650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6560341044226083802703 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6560341044226083802703 ≤ (6548649532650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (6560341044226083802703 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 6560341044226083802703 ≤ (6548649532650000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G018082F00AtanIndex]
theorem q11EdgeS005G018082F00AtanRatio_exact : (q11EdgeS005G018082F00AtanReduced - (q11EdgeS005G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082F00AtanReduced * ((q11EdgeS005G018082F00AtanIndex : Rat) / 4)) = q11EdgeS005G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G018082F00AtanReduced = N3.frac (6548649532650000000000) (6560341044226083802703) := by simp only [q11EdgeS005G018082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G018082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G018082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26241364176904335210812 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6548649532650000000000 : Int) * 4 - (3 : Int) * 6560341044226083802703) * (26241364176904335210812 : Int) = (6513574997921748591891 : Int) * 6560341044226083802703 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082F00AtanReduced - ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6513574997921748591891) (26241364176904335210812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6548649532650000000000 : Int) * (3 : Int) * (6560341044226083802703 : Int) = (4911487149487500000000 : Int) * 6560341044226083802703 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F00AtanReduced * ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4911487149487500000000) (6560341044226083802703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6560341044226083802703 + (4911487149487500000000 : Int) * 1) * (6560341044226083802703 : Int) = (11471828193713583802703 : Int) * 1 * 6560341044226083802703 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082F00AtanReduced * ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11471828193713583802703) (6560341044226083802703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26241364176904335210812 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6560341044226083802703 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45887312774854335210812 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11471828193713583802703 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6513574997921748591891 : Int) * 6560341044226083802703 * (45887312774854335210812 : Int) = (6513574997921748591891 : Int) * 26241364176904335210812 * (11471828193713583802703 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082F00AtanReduced - ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F00AtanReduced * ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6513574997921748591891) (45887312774854335210812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082F00AtanRatio = N3.frac (6513574997921748591891) (45887312774854335210812) := by simp only [q11EdgeS005G018082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (45887312774854335210812 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (45887312774854335210812 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6513574997921748591891 : Int) * 45887312774854335210812 = (6513574997921748591891 : Int) * 45887312774854335210812 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082F00AtanReduced - ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F00AtanReduced * ((q11EdgeS005G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082F00AtanDown_exact : rdn q11EdgeS005G018082F00AtanRatio = q11EdgeS005G018082F00AtanDown := by
  have hBridge1 : q11EdgeS005G018082F00AtanRatio = N3.frac (6513574997921748591891) (45887312774854335210812) := by simp only [q11EdgeS005G018082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (45887312774854335210812 : Nat) := by decide +kernel
  have hInt3 : (156072583368 : Int) * 45887312774854335210812 ≤ (6513574997921748591891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6513574997921748591891 : Int) * 1099511627776 < ((156072583368 : Int)+1) * 45887312774854335210812 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082F00AtanRatio) = N3.frac (156072583368) 1099511627776 := root129_rdn_cert (156072583368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (156072583368 : Int) * 137438953472 = (19509072921 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082F00AtanRatio) = q11EdgeS005G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082F00AtanUp_exact : rup q11EdgeS005G018082F00AtanRatio = q11EdgeS005G018082F00AtanUp := by
  have hBridge1 : q11EdgeS005G018082F00AtanRatio = N3.frac (6513574997921748591891) (45887312774854335210812) := by simp only [q11EdgeS005G018082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (45887312774854335210812 : Nat) := by decide +kernel
  have hInt3 : ((156072583369 : Int)-1) * 45887312774854335210812 < (6513574997921748591891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6513574997921748591891 : Int) * 1099511627776 ≤ (156072583369 : Int) * 45887312774854335210812 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082F00AtanRatio) = N3.frac (156072583369) 1099511627776 := root129_rup_cert (156072583369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F00AtanUp = N3.frac (156072583369) (1099511627776) := by simp only [q11EdgeS005G018082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (156072583369 : Int) * 1099511627776 = (156072583369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082F00AtanRatio) = q11EdgeS005G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082F00AtanH0 : Rat := ((919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G018082F00AtanH1 : Rat := ((48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G018082F00AtanH2 : Rat := ((511624876118750830553426390724729606709011533593508378181121280585453 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G018082F00AtanH3 : Rat := ((3864435817365503872608224413521202418913274151 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G018082F00AtanH4 : Rat := ((204358689910132330152455 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F00AtanP1 : Rat := ((380603926236895472241 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G018082F00AtanP2 : Rat := ((144859348666940169629216701100286401562081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G018082F00AtanP3 : Rat := ((55134036854756818778964306052343460437017052728405738573693521 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G018082F00AtanP4 : Rat := ((20984230896210140699804656009245088821907124522335490765543069367832962436897050561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G018082F00AtanP5 : Rat := ((7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G018082F00AtanP6 : Rat := ((3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G018082F00AtanH6_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 6 0 = q11EdgeS005G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082F00AtanH5_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 5 1 = q11EdgeS005G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-380603926236895472241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH6)) = q11EdgeS005G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 5 0 q11EdgeS005G018082F00AtanH6 q11EdgeS005G018082F00AtanH5 q11EdgeS005G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a5548e524354b16 : q11EdgeS005G018082F00AtanH4 = N3.frac (204358689910132330152455) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanH4_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 4 2 = q11EdgeS005G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH4 = N3.frac (204358689910132330152455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7a5548e524354b16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-380603926236895472241 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-380603926236895472241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH5) = N3.frac (-380603926236895472241) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-380603926236895472241 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (204358689910132330152455 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH5)) = N3.frac (204358689910132330152455) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (204358689910132330152455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (204358689910132330152455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH5)) = q11EdgeS005G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 4 1 q11EdgeS005G018082F00AtanH5 q11EdgeS005G018082F00AtanH4 q11EdgeS005G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08e8a13018cf02f8 : q11EdgeS005G018082F00AtanH3 = N3.frac (3864435817365503872608224413521202418913274151) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanH3_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 3 3 = q11EdgeS005G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH3 = N3.frac (3864435817365503872608224413521202418913274151) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_08e8a13018cf02f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH4 = N3.frac (204358689910132330152455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7a5548e524354b16
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-380603926236895472241 : Int) * (204358689910132330152455 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-8642191082269400043151714637844172305611295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH4) = N3.frac (-8642191082269400043151714637844172305611295) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-8642191082269400043151714637844172305611295 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3864435817365503872608224413521202418913274151 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH4)) = N3.frac (3864435817365503872608224413521202418913274151) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3864435817365503872608224413521202418913274151 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3864435817365503872608224413521202418913274151 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH4)) = q11EdgeS005G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 3 2 q11EdgeS005G018082F00AtanH4 q11EdgeS005G018082F00AtanH3 q11EdgeS005G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_509b21354ce25a8e : q11EdgeS005G018082F00AtanH2 = N3.frac (511624876118750830553426390724729606709011533593508378181121280585453) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanH2_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 2 4 = q11EdgeS005G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH2 = N3.frac (511624876118750830553426390724729606709011533593508378181121280585453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_509b21354ce25a8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH3 = N3.frac (3864435817365503872608224413521202418913274151) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_08e8a13018cf02f8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-380603926236895472241 : Int) * (3864435817365503872608224413521202418913274151 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-1470819444779797098782729940079656751700699308079528416024643342391 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH3) = N3.frac (-1470819444779797098782729940079656751700699308079528416024643342391) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-1470819444779797098782729940079656751700699308079528416024643342391 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (511624876118750830553426390724729606709011533593508378181121280585453 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH3)) = N3.frac (511624876118750830553426390724729606709011533593508378181121280585453) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (511624876118750830553426390724729606709011533593508378181121280585453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (511624876118750830553426390724729606709011533593508378181121280585453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH3)) = q11EdgeS005G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 2 3 q11EdgeS005G018082F00AtanH3 q11EdgeS005G018082F00AtanH2 q11EdgeS005G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19fcb44d7cf22b5c : q11EdgeS005G018082F00AtanH1 = N3.frac (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanH1_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 1 5 = q11EdgeS005G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH1 = N3.frac (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_19fcb44d7cf22b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH2 = N3.frac (511624876118750830553426390724729606709011533593508378181121280585453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_509b21354ce25a8e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-380603926236895472241 : Int) * (511624876118750830553426390724729606709011533593508378181121280585453 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-194726436611261824962789438260806989813252731683335665970577301454177736683663553389910173 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH2) = N3.frac (-194726436611261824962789438260806989813252731683335665970577301454177736683663553389910173) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-194726436611261824962789438260806989813252731683335665970577301454177736683663553389910173 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH2)) = N3.frac (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH2)) = q11EdgeS005G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 1 4 q11EdgeS005G018082F00AtanH2 q11EdgeS005G018082F00AtanH1 q11EdgeS005G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a18faa02e78d86d3 : q11EdgeS005G018082F00AtanH0 = N3.frac (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanH0_exact : hsum (-q11EdgeS005G018082F00AtanDown ^ 2) 0 6 = q11EdgeS005G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge8 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (-380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F00AtanH0 = N3.frac (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a18faa02e78d86d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F00AtanH1 = N3.frac (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_19fcb44d7cf22b5c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-380603926236895472241 : Int) * (48431998870714785975946106062568241030861200027536584033020397658227266815504298832368268841 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-6144469641898311737582795820272957013905745481282102875681239421736283797020604232212726030389178569837446914227 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH1) = N3.frac (-6144469641898311737582795820272957013905745481282102875681239421736283797020604232212726030389178569837446914227) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-6144469641898311737582795820272957013905745481282102875681239421736283797020604232212726030389178569837446914227 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH1)) = N3.frac (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F00AtanDown ^ 2)) * q11EdgeS005G018082F00AtanH1)) = q11EdgeS005G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F00AtanDown ^ 2) 0 5 q11EdgeS005G018082F00AtanH1 q11EdgeS005G018082F00AtanH0 q11EdgeS005G018082F00AtanH1_exact hBridge33
theorem q11EdgeS005G018082F00AtanP0_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef9d2da31bd0cbeb : q11EdgeS005G018082F00AtanP1 = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP1_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP1 = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef9d2da31bd0cbeb
  have hBridge2 : q11EdgeS005G018082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP0 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380603926236895472241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (380603926236895472241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP0 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 0 q11EdgeS005G018082F00AtanP0 q11EdgeS005G018082F00AtanP1 q11EdgeS005G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_27c6e71e23a7e602 : q11EdgeS005G018082F00AtanP2 = N3.frac (144859348666940169629216701100286401562081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP2_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP2 = N3.frac (144859348666940169629216701100286401562081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_27c6e71e23a7e602
  have hBridge2 : q11EdgeS005G018082F00AtanP1 = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef9d2da31bd0cbeb
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380603926236895472241 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (144859348666940169629216701100286401562081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP1 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (144859348666940169629216701100286401562081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144859348666940169629216701100286401562081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (144859348666940169629216701100286401562081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP1 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 1 q11EdgeS005G018082F00AtanP1 q11EdgeS005G018082F00AtanP2 q11EdgeS005G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc749ff62c014ea4 : q11EdgeS005G018082F00AtanP3 = N3.frac (55134036854756818778964306052343460437017052728405738573693521) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP3_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP3 = N3.frac (55134036854756818778964306052343460437017052728405738573693521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc749ff62c014ea4
  have hBridge2 : q11EdgeS005G018082F00AtanP2 = N3.frac (144859348666940169629216701100286401562081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_27c6e71e23a7e602
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144859348666940169629216701100286401562081 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (55134036854756818778964306052343460437017052728405738573693521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP2 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (55134036854756818778964306052343460437017052728405738573693521) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55134036854756818778964306052343460437017052728405738573693521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (55134036854756818778964306052343460437017052728405738573693521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP2 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 2 q11EdgeS005G018082F00AtanP2 q11EdgeS005G018082F00AtanP3 q11EdgeS005G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5835aa12ecf9fcea : q11EdgeS005G018082F00AtanP4 = N3.frac (20984230896210140699804656009245088821907124522335490765543069367832962436897050561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP4_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP4 = N3.frac (20984230896210140699804656009245088821907124522335490765543069367832962436897050561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5835aa12ecf9fcea
  have hBridge2 : q11EdgeS005G018082F00AtanP3 = N3.frac (55134036854756818778964306052343460437017052728405738573693521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc749ff62c014ea4
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55134036854756818778964306052343460437017052728405738573693521 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20984230896210140699804656009245088821907124522335490765543069367832962436897050561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP3 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (20984230896210140699804656009245088821907124522335490765543069367832962436897050561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20984230896210140699804656009245088821907124522335490765543069367832962436897050561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20984230896210140699804656009245088821907124522335490765543069367832962436897050561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP3 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 3 q11EdgeS005G018082F00AtanP3 q11EdgeS005G018082F00AtanP4 q11EdgeS005G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00356a6f966bef02 : q11EdgeS005G018082F00AtanP5 = N3.frac (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP5_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP5 = N3.frac (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_00356a6f966bef02
  have hBridge2 : q11EdgeS005G018082F00AtanP4 = N3.frac (20984230896210140699804656009245088821907124522335490765543069367832962436897050561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5835aa12ecf9fcea
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20984230896210140699804656009245088821907124522335490765543069367832962436897050561 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP4 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP4 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 4 q11EdgeS005G018082F00AtanP4 q11EdgeS005G018082F00AtanP5 q11EdgeS005G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc0485fc2444e69c : q11EdgeS005G018082F00AtanP6 = N3.frac (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanP6_exact : (q11EdgeS005G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G018082F00AtanP6 = N3.frac (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bc0485fc2444e69c
  have hBridge2 : q11EdgeS005G018082F00AtanP5 = N3.frac (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_00356a6f966bef02
  have hBridge3 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19509072921 : Int) * (19509072921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (380603926236895472241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F00AtanDown ^ 2) = (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanDown) := pow_two q11EdgeS005G018082F00AtanDown
  have hBridge10 : (q11EdgeS005G018082F00AtanDown ^ 2) = N3.frac (380603926236895472241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7986680668159147359129923448451451303597240178947441084463495360625383644410955672631843441348148977201 : Int) * (380603926236895472241 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F00AtanP5 * (q11EdgeS005G018082F00AtanDown ^ 2)) = N3.frac (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F00AtanP5 * (q11EdgeS005G018082F00AtanDown ^ 2)) = q11EdgeS005G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F00AtanDown ^ 2) 5 q11EdgeS005G018082F00AtanP5 q11EdgeS005G018082F00AtanP6 q11EdgeS005G018082F00AtanP5_exact hBridge19
def q11EdgeS005G018082F00AtanSeries : QI := ⟨((338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987 : Rat) / (385 * 2 ^ 481)), ((338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197 : Rat) / (385 * 2 ^ 481))⟩
def q11EdgeS005G018082F00AtanShifted : QI := ⟨((179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779 : Rat) / (36716461181640625 * 2 ^ 481)), ((179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181 : Rat) / (36716461181640625 * 2 ^ 481))⟩
def q11EdgeS005G018082F00AtanPositive : QI := ⟨((180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Rat) / (36716461181640625 * 2 ^ 481)), ((180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Rat) / (36716461181640625 * 2 ^ 481))⟩
def q11EdgeS005G018082F00AtanValue : QI := ⟨((864535033941 : Rat) / 1099511627776), ((108066879243 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5282ef0d4c642fc9 : q11EdgeS005G018082F00AtanSeries.lo = N3.frac (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987) (((385 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aafe99489b92160 : q11EdgeS005G018082F00AtanSeries.hi = N3.frac (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197) (((385 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanSeries_exact : atser q11EdgeS005G018082F00AtanRatio = q11EdgeS005G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082F00AtanRatio q11EdgeS005G018082F00AtanDown q11EdgeS005G018082F00AtanUp q11EdgeS005G018082F00AtanH0 q11EdgeS005G018082F00AtanP6 q11EdgeS005G018082F00AtanSeries
    q11EdgeS005G018082F00AtanDown_exact q11EdgeS005G018082F00AtanUp_exact q11EdgeS005G018082F00AtanH0_exact q11EdgeS005G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00AtanDown = N3.frac (19509072921) (137438953472) := by simp only [q11EdgeS005G018082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F00AtanUp = N3.frac (156072583369) (1099511627776) := by simp only [q11EdgeS005G018082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F00AtanH0 = N3.frac (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a18faa02e78d86d3
  have hBridge7 : q11EdgeS005G018082F00AtanP6 = N3.frac (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bc0485fc2444e69c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (19509072921 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19509072921 : Int) * (919744958190857700025566034657955272658683342600333922951961153195121802264162628518915967092822034913472598024013 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (17943371458067539105333111334442862707054690874637940261819805717642883381848491624778565829885101454802544840185790126051973 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) = N3.frac (17943371458067539105333111334442862707054690874637940261819805717642883381848491624778565829885101454802544840185790126051973) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19509072921 : Int) * (3039762019901683166219007434345072224742013311599821898656557339959311731899860541950181330736694584928133428771252037377441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (59302938908748190140404779892879133909503638108353620591503449080083999750605181182636667130514993307868782606316115425666314069375161 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) = N3.frac (59302938908748190140404779892879133909503638108353620591503449080083999750605181182636667130514993307868782606316115425666314069375161) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (59302938908748190140404779892879133909503638108353620591503449080083999750605181182636667130514993307868782606316115425666314069375161 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4561764531442168472338829222529164146884895239104124660884880698467999980815783167895128240808845639066829431255085801974331851490397 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat)) = N3.frac (4561764531442168472338829222529164146884895239104124660884880698467999980815783167895128240808845639066829431255085801974331851490397) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((17943371458067539105333111334442862707054690874637940261819805717642883381848491624778565829885101454802544840185790126051973 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (4561764531442168472338829222529164146884895239104124660884880698467999980815783167895128240808845639066829431255085801974331851490397 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) - ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat))) = N3.frac (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((17943371458067539105333111334442862707054690874637940261819805717642883381848491624778565829885101454802544840185790126051973 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (4561764531442168472338829222529164146884895239104124660884880698467999980815783167895128240808845639066829431255085801974331851490397 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (338940703854788208421914053097872518257189648961510839348534638195913781714673668021147110974062580977270638848576015478962751664488361108373491677 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) + ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat))) = N3.frac (338940703854788208421914053097872518257189648961510839348534638195913781714673668021147110974062580977270638848576015478962751664488361108373491677) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((156072583369 : Int) * 137438953472 - (19509072921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082F00AtanUp - q11EdgeS005G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((338940703854788208421914053097872518257189648961510839348534638195913781714673668021147110974062580977270638848576015478962751664488361108373491677 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 481 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197 : Int) * ((385 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) + ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F00AtanUp - q11EdgeS005G018082F00AtanDown)) = N3.frac (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082F00AtanSeries.lo = N3.frac (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5282ef0d4c642fc9
  have hBridge52 : q11EdgeS005G018082F00AtanSeries.hi = N3.frac (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6aafe99489b92160
  have hInt53 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987 : Int) * ((385 * 2 ^ 481 : Nat) : Int) = (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987 : Int) * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) - ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat))) = q11EdgeS005G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197 : Int) * ((385 * 2 ^ 481 : Nat) : Int) = (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197 : Int) * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanH0) + ((q11EdgeS005G018082F00AtanDown * q11EdgeS005G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F00AtanUp - q11EdgeS005G018082F00AtanDown)) = q11EdgeS005G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57ae4f68b786bcdd : q11EdgeS005G018082F00AtanShifted.lo = N3.frac (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb25f7b28bef1983 : q11EdgeS005G018082F00AtanShifted.hi = N3.frac (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanShifted_exact : atanS q11EdgeS005G018082F00AtanReduced = q11EdgeS005G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082F00AtanReduced q11EdgeS005G018082F00AtanRatio q11EdgeS005G018082F00AtanIndex q11EdgeS005G018082F00AtanSeries q11EdgeS005G018082F00AtanShifted
    q11EdgeS005G018082F00AtanIndex_exact q11EdgeS005G018082F00AtanRatio_exact q11EdgeS005G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F00AtanSeries.lo = N3.frac (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5282ef0d4c642fc9
  have hBridge9 : q11EdgeS005G018082F00AtanSeries.hi = N3.frac (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6aafe99489b92160
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 481 : Nat) : Int) + (338940703851275649732703583374171619755842192568409470014424462207032423576853308035918957934783332231847827706494556816896335596968125582725885987 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779 : Int) * 1000000000000000000000 * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G018082F00AtanSeries.lo) = N3.frac (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 481 : Nat) : Int) + (338940703856974403022334433198352906273102787599996401253726962049104201454396684629925690665317139996995630823114246500981599152804070652334559197 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181 : Int) * 1000000000000000000000 * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G018082F00AtanSeries.hi) = N3.frac (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082F00AtanShifted.lo = N3.frac (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57ae4f68b786bcdd
  have hBridge21 : q11EdgeS005G018082F00AtanShifted.hi = N3.frac (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb25f7b28bef1983
  have hInt22 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G018082F00AtanSeries.lo) = q11EdgeS005G018082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G018082F00AtanSeries.hi) = q11EdgeS005G018082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_28c41987bf061e14 : q11EdgeS005G018082F00AtanPositive.lo = N3.frac (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d64890216c9cc082 : q11EdgeS005G018082F00AtanPositive.hi = N3.frac (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F00AtanPositive_exact : atanP q11EdgeS005G018082F00AtanMagnitude = q11EdgeS005G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082F00AtanMagnitude q11EdgeS005G018082F00AtanReduced q11EdgeS005G018082F00AtanShifted q11EdgeS005G018082F00AtanPositive
    q11EdgeS005G018082F00AtanReduced_exact q11EdgeS005G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00AtanMagnitude = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 6548649532650000000000 < (6560341044226083802703 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082F00AtanShifted.lo = N3.frac (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57ae4f68b786bcdd
  have hBridge24 : q11EdgeS005G018082F00AtanShifted.hi = N3.frac (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb25f7b28bef1983
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) - (179839531617512191520732371020162410284792929326339945424625749354201596009272111447735522130105199314100968058346435435177685569290695295539077545364005898127181 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F00AtanShifted.hi) = N3.frac (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) - (179839531616968716055717474988980636094326580211108653720950582231177246256492634571198364215998350855559056092406095535935443681931130688945166550712874079385779 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F00AtanShifted.lo) = N3.frac (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082F00AtanPositive.lo = N3.frac (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28c41987bf061e14
  have hBridge46 : q11EdgeS005G018082F00AtanPositive.hi = N3.frac (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d64890216c9cc082
  have hInt47 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F00AtanShifted.hi) = q11EdgeS005G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F00AtanShifted.lo) = q11EdgeS005G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082F00AtanValue_exact : atanI q11EdgeS005G018082F00AtanArgument = q11EdgeS005G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082F00AtanArgument q11EdgeS005G018082F00AtanMagnitude q11EdgeS005G018082F00AtanPositive q11EdgeS005G018082F00AtanValue
    q11EdgeS005G018082F00AtanMagnitude_exact q11EdgeS005G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00AtanArgument = N3.frac (6560341044226083802703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6548649532650000000000 ≤ (6560341044226083802703 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F00AtanPositive.lo = N3.frac (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28c41987bf061e14
  have hBridge10 : q11EdgeS005G018082F00AtanPositive.hi = N3.frac (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d64890216c9cc082
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (864535033941 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) ≤ (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84387333152110620818246414471016776151125664634508605331725326660410971878324513027574634489370604476324121217564630172079575001085205575725788125245221847957504 rfl
  have hInt13 : (180248434360205557189894208859052388708536997877206357098795030848685332494591110806554886456877267056884068639824023168408798085496616917203338233975735227545779 : Int) * 1099511627776 < ((864535033941 : Int)+1) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144851785780929427605885919946396749947737991395386012336574430239569214478336284806119413377344713993015891996878872218733770075766828009426211874754778152042495 rfl
  have hBridge14 : (rdn q11EdgeS005G018082F00AtanPositive.lo) = N3.frac (864535033941) 1099511627776 := root129_rdn_cert (864535033941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((864535033944 : Int)-1) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) < (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223466689741132783342070958694587933471878962017093802707047401574023576769137109264367984226773030273472588410326205289808831384637922914516839715883001594249215 rfl
  have hInt17 : (180248434360749032656055300484899363141124008664524716432964516251859155335712086467591945302767419504594450845097939659997740038928399035751315954011127214212941 : Int) * 1099511627776 ≤ (864535033944 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5772429191907265082061375722825592626984694012800814961252355325956609587523688569326063639942288195867424804117297101004513692214110670635160284116998405750784 rfl
  have hBridge18 : (rup q11EdgeS005G018082F00AtanPositive.hi) = N3.frac (864535033944) 1099511627776 := root129_rup_cert (864535033944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082F00AtanValue.lo = N3.frac (864535033941) (1099511627776) := by simp only [q11EdgeS005G018082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082F00AtanValue.hi = N3.frac (108066879243) (137438953472) := by simp only [q11EdgeS005G018082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (864535033941 : Int) * 1099511627776 = (864535033941 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082F00AtanPositive.lo) = q11EdgeS005G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (864535033944 : Int) * 137438953472 = (108066879243 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082F00AtanPositive.hi) = q11EdgeS005G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082F00 : EV := ⟨⟨((35278928093 : Rat) / 274877906944), ((141115712377 : Rat) / 1099511627776)⟩, ⟨((755823666437 : Rat) / 2199023255552), ((755823666439 : Rat) / 2199023255552)⟩, ⟨((864535033941 : Rat) / 1099511627776), ((108066879243 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G018082F00AtU_exact : edge q11EdgeS005G018082F00U q11EdgeS005G018082Y = q11EdgeS005G018082F00 := by
  refine q11Edge082_exact q11EdgeS005G018082F00U q11EdgeS005G018082Y q11EdgeS005G018082F00LogArgument q11EdgeS005G018082F00AtanArgument q11EdgeS005G018082F00LogValue q11EdgeS005G018082F00AtanValue q11EdgeS005G018082F00
    q11EdgeS005G018082F00LogArgument_exact q11EdgeS005G018082F00AtanArgument_exact q11EdgeS005G018082F00LogValue_exact q11EdgeS005G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F00U = N3.frac (19681023132678251408109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (19681023132678251408109 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082F00LogValue.lo = N3.frac (755823666437) (1099511627776) := by simp only [q11EdgeS005G018082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082F00LogValue.hi = N3.frac (755823666439) (1099511627776) := by simp only [q11EdgeS005G018082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (755823666437 : Int) * (2199023255552 : Int) = (755823666437 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) = N3.frac (755823666437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (755823666439 : Int) * (2199023255552 : Int) = (755823666439 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) = N3.frac (755823666439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082F00AtanValue.lo = N3.frac (864535033941) (1099511627776) := by simp only [q11EdgeS005G018082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082F00AtanValue.hi = N3.frac (108066879243) (137438953472) := by simp only [q11EdgeS005G018082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((755823666437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1443199589115 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1443199589115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (19681023132678251408109 : Int) * (-1443199589115 : Int) * (8672906395709053200918571384832000 : Int) = (-5680728899688812512335915795826707 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (-5680728899688812512335915795826707) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (864535033941 : Int) * (33878540608238489066088169472 : Int) = (26538454434268507207845234375 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.lo) = N3.frac (26538454434268507207845234375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5680728899688812512335915795826707 : Int) * 33878540608238489066088169472 + (26538454434268507207845234375 : Int) * 8672906395709053200918571384832000) * (8672906395709053200918571384832000 : Int) = (1113115435483925332872464204173293 : Int) * 8672906395709053200918571384832000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.lo)) = N3.frac (1113115435483925332872464204173293) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((755823666439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1443199589113 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1443199589113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (19681023132678251408109 : Int) * (-1443199589113 : Int) * (43364531978545266004592856924160000 : Int) = (-28403644498404700515414222476317317 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (-28403644498404700515414222476317317) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (108066879243 : Int) * (4234817576029811133261021184 : Int) = (3317306804295074698987265625 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.hi) = N3.frac (3317306804295074698987265625) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-28403644498404700515414222476317317 : Int) * 4234817576029811133261021184 + (3317306804295074698987265625 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (5565577177576864402215377523682683 : Int) * 43364531978545266004592856924160000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.hi)) = N3.frac (5565577177576864402215377523682683) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8672906395709053200918571384832000 : Nat) := by decide +kernel
  have hInt79 : (141115712372 : Int) * 8672906395709053200918571384832000 ≤ (1113115435483925332872464204173293 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1113115435483925332872464204173293 : Int) * 1099511627776 < ((141115712372 : Int)+1) * 8672906395709053200918571384832000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.lo))) = N3.frac (141115712372) 1099511627776 := root129_rdn_cert (141115712372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((141115712377 : Int)-1) * 43364531978545266004592856924160000 < (5565577177576864402215377523682683 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5565577177576864402215377523682683 : Int) * 1099511627776 ≤ (141115712377 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.hi))) = N3.frac (141115712377) 1099511627776 := root129_rup_cert (141115712377 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082F00.g.lo = N3.frac (35278928093) (274877906944) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (141115712372 : Int) * 274877906944 = (35278928093 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.lo))) = q11EdgeS005G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082F00.g.hi = N3.frac (141115712377) (1099511627776) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (141115712377 : Int) * 1099511627776 = (141115712377 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F00AtanValue.hi))) = q11EdgeS005G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082F00.l.lo = N3.frac (755823666437) (2199023255552) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (755823666437 : Int) * 2199023255552 = (755823666437 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.lo) = q11EdgeS005G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082F00.l.hi = N3.frac (755823666439) (2199023255552) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (755823666439 : Int) * 2199023255552 = (755823666439 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F00LogValue.hi) = q11EdgeS005G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082F00.a.lo = N3.frac (864535033941) (1099511627776) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (864535033941 : Int) * 1099511627776 = (864535033941 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082F00AtanValue.lo = q11EdgeS005G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082F00.a.hi = N3.frac (108066879243) (137438953472) := by simp only [q11EdgeS005G018082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (108066879243 : Int) * 137438953472 = (108066879243 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082F00AtanValue.hi = q11EdgeS005G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082F00_exact : edge (q11EdgeS005G018082X + frequencyEdge 0) q11EdgeS005G018082Y = q11EdgeS005G018082F00 := by
  rw [q11EdgeS005G018082F00U_exact]
  exact q11EdgeS005G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
