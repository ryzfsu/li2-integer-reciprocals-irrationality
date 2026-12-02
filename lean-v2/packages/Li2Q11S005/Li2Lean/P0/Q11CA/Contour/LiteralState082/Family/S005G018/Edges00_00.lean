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

def q11EdgeS005G018082P00U : Rat := ((4891093602922137754359 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082P00LogArgument : Rat := ((409886092945839429290068743060250259423500881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082P00AtanArgument : Rat := ((543454844769126417151 : Rat) / 2182883177550000000000)
theorem q11EdgeS005G018082P00U_exact : q11EdgeS005G018082X - pinnedEdge 0 = q11EdgeS005G018082P00U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (8 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (4891093602922137754359 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 0) = N3.frac (4891093602922137754359) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P00U = N3.frac (4891093602922137754359) (19719906039674818205000) := by simp only [q11EdgeS005G018082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4891093602922137754359 : Int) * 19719906039674818205000 = (4891093602922137754359 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 0) = q11EdgeS005G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P00LogArgument_exact : q11EdgeS005G018082P00U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P00LogArgument := by
  have hBridge1 : q11EdgeS005G018082P00U = N3.frac (4891093602922137754359) (19719906039674818205000) := by simp only [q11EdgeS005G018082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4891093602922137754359 : Int) * (4891093602922137754359 : Int) * (388874694213603372713468659599799422025000000 : Int) = (23922796632545858545866243060250259423500881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00U * q11EdgeS005G018082P00U) = N3.frac (23922796632545858545866243060250259423500881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00U ^ 2) = (q11EdgeS005G018082P00U * q11EdgeS005G018082P00U) := pow_two q11EdgeS005G018082P00U
  have hBridge8 : (q11EdgeS005G018082P00U ^ 2) = N3.frac (23922796632545858545866243060250259423500881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23922796632545858545866243060250259423500881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P00U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P00LogArgument = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 = (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P00U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P00AtanArgument_exact : q11EdgeS005G018082P00U / q11EdgeS005G018082Y = q11EdgeS005G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P00U = N3.frac (4891093602922137754359) (19719906039674818205000) := by simp only [q11EdgeS005G018082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4891093602922137754359 : Int) * 3943981207934963641 * (2182883177550000000000 : Int) = (543454844769126417151 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00U / q11EdgeS005G018082Y) = N3.frac (543454844769126417151) (2182883177550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P00AtanArgument = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (543454844769126417151 : Int) * 2182883177550000000000 = (543454844769126417151 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P00U / q11EdgeS005G018082Y) = q11EdgeS005G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P00LogK : Int := 0
def q11EdgeS005G018082P00LogDown : Rat := ((1158919651917 : Rat) / 1099511627776)
def q11EdgeS005G018082P00LogUp : Rat := ((579459825959 : Rat) / 549755813888)
def q11EdgeS005G018082P00LogY : Rat := ((59408024141 : Rat) / 2258431279693)
theorem q11EdgeS005G018082P00LogK_exact : logRed q11EdgeS005G018082P00LogArgument = q11EdgeS005G018082P00LogK := by
  have hBridge1 : q11EdgeS005G018082P00LogArgument = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (88621972428481441774304587127458649698361521 : Int) * 409886092945839429290068743060250259423500881 + (-93410331318477107363023955716664154841027016 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P00LogArgument.num = (409886092945839429290068743060250259423500881 : Int) ∧ q11EdgeS005G018082P00LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (88621972428481441774304587127458649698361521) (-93410331318477107363023955716664154841027016) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 409886092945839429290068743060250259423500881 := by decide +kernel
  have hInt6 : (409886092945839429290068743060250259423500881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 409886092945839429290068743060250259423500881 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (409886092945839429290068743060250259423500881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P00LogArgument / pow2z (0 : Int)) = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (409886092945839429290068743060250259423500881 : Int) * 3 ≤ (4 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 388874694213603372713468659599799422025000000 ≤ (409886092945839429290068743060250259423500881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 409886092945839429290068743060250259423500881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P00LogDown_exact : rdn (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK) = q11EdgeS005G018082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogArgument = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (409886092945839429290068743060250259423500881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK) = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : (1158919651917 : Int) * 388874694213603372713468659599799422025000000 ≤ (409886092945839429290068743060250259423500881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (409886092945839429290068743060250259423500881 : Int) * 1099511627776 < ((1158919651917 : Int)+1) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK)) = N3.frac (1158919651917) 1099511627776 := root129_rdn_cert (1158919651917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P00LogDown = N3.frac (1158919651917) (1099511627776) := by simp only [q11EdgeS005G018082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1158919651917 : Int) * 1099511627776 = (1158919651917 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK)) = q11EdgeS005G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P00LogUp_exact : rup (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK) = q11EdgeS005G018082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogArgument = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (409886092945839429290068743060250259423500881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (409886092945839429290068743060250259423500881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK) = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : ((1158919651918 : Int)-1) * 388874694213603372713468659599799422025000000 < (409886092945839429290068743060250259423500881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (409886092945839429290068743060250259423500881 : Int) * 1099511627776 ≤ (1158919651918 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK)) = N3.frac (1158919651918) 1099511627776 := root129_rup_cert (1158919651918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P00LogUp = N3.frac (579459825959) (549755813888) := by simp only [q11EdgeS005G018082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1158919651918 : Int) * 549755813888 = (579459825959 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P00LogArgument / pow2z q11EdgeS005G018082P00LogK)) = q11EdgeS005G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P00LogY_exact : logCoordinate q11EdgeS005G018082P00LogDown = q11EdgeS005G018082P00LogY := by
  have hBridge1 : q11EdgeS005G018082P00LogDown = N3.frac (1158919651917) (1099511627776) := by simp only [q11EdgeS005G018082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1158919651917 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59408024141 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P00LogDown - (1 : Rat)) = N3.frac (59408024141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1158919651917 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258431279693 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P00LogDown + (1 : Rat)) = N3.frac (2258431279693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59408024141 : Int) * 1099511627776 * (2258431279693 : Int) = (59408024141 : Int) * 1099511627776 * (2258431279693 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P00LogDown - (1 : Rat)) / (q11EdgeS005G018082P00LogDown + (1 : Rat))) = N3.frac (59408024141) (2258431279693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P00LogDown = ((q11EdgeS005G018082P00LogDown - (1 : Rat)) / (q11EdgeS005G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P00LogDown = N3.frac (59408024141) (2258431279693) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59408024141 : Int) * 2258431279693 = (59408024141 : Int) * 2258431279693 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P00LogDown = q11EdgeS005G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P00LogH0 : Rat := ((11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292 : Rat) / 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785)
def q11EdgeS005G018082P00LogH1 : Rat := ((782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147 : Rat) / 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465)
def q11EdgeS005G018082P00LogH2 : Rat := ((92000297021696568265831526647353608842100042469767720232674045201143663092832 : Rat) / 459774118469818930173549759564638781065526847307300923055459276977982172262785)
def q11EdgeS005G018082P00LogH3 : Rat := ((2576893772288729997787933004515826958035995469986655 : Rat) / 18028548209799784028830585271675179267091209076802693)
def q11EdgeS005G018082P00LogH4 : Rat := ((56137394116044416285007668 : Rat) / 504950672664480397823250651)
def q11EdgeS005G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P00LogP1 : Rat := ((3529313332337638787881 : Rat) / 5100511845095761594174249)
def q11EdgeS005G018082P00LogP2 : Rat := ((12456052597816208375051466610065750912470161 : Rat) / 26015221081962170315772850319877603560016174714001)
def q11EdgeS005G018082P00LogP3 : Rat := ((43961312501771624804667843076425597919186048481284946887620918841 : Rat) / 132690943281333024581111041721396473611984660117547163940969488305333960249)
def q11EdgeS005G018082P00LogP4 : Rat := ((155153246319563913309172137465440721569397836420911968744739565008139078773294715365921 : Rat) / 676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001)
def q11EdgeS005G018082P00LogP5 : Rat := ((547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401 : Rat) / 3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249)
def q11EdgeS005G018082P00LogP6 : Rat := ((1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281 : Rat) / 17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001)
theorem q11EdgeS005G018082P00LogH6_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 6 0 = q11EdgeS005G018082P00LogH6 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P00LogH5_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 5 1 = q11EdgeS005G018082P00LogH5 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5100511845095761594174249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH6)) = q11EdgeS005G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 5 0 q11EdgeS005G018082P00LogH6 q11EdgeS005G018082P00LogH5 q11EdgeS005G018082P00LogH6_exact hBridge32
theorem q11EdgeS005G018082P00LogH4_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 4 2 = q11EdgeS005G018082P00LogH4 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH4 = N3.frac (56137394116044416285007668) (504950672664480397823250651) := by simp only [q11EdgeS005G018082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56105630296053377535916739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (1 : Int) * (56105630296053377535916739 : Int) = (3529313332337638787881 : Int) * 5100511845095761594174249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH5) = N3.frac (3529313332337638787881) (56105630296053377535916739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56105630296053377535916739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (504950672664480397823250651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56105630296053377535916739 + (3529313332337638787881 : Int) * 9) * (504950672664480397823250651 : Int) = (56137394116044416285007668 : Int) * 9 * 56105630296053377535916739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH5)) = N3.frac (56137394116044416285007668) (504950672664480397823250651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504950672664480397823250651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (504950672664480397823250651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56137394116044416285007668 : Int) * 504950672664480397823250651 = (56137394116044416285007668 : Int) * 504950672664480397823250651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH5)) = q11EdgeS005G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 4 1 q11EdgeS005G018082P00LogH5 q11EdgeS005G018082P00LogH4 q11EdgeS005G018082P00LogH5_exact hBridge32
theorem q11EdgeS005G018082P00LogH3_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 3 3 = q11EdgeS005G018082P00LogH3 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH3 = N3.frac (2576893772288729997787933004515826958035995469986655) (18028548209799784028830585271675179267091209076802693) := by simp only [q11EdgeS005G018082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH4 = N3.frac (56137394116044416285007668) (504950672664480397823250651) := by simp only [q11EdgeS005G018082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (504950672664480397823250651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2575506887114254861261512181667882752441601296686099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (56137394116044416285007668 : Int) * (2575506887114254861261512181667882752441601296686099 : Int) = (198126453496448075202974692563457942056310471508 : Int) * 5100511845095761594174249 * 504950672664480397823250651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH4) = N3.frac (198126453496448075202974692563457942056310471508) (2575506887114254861261512181667882752441601296686099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2575506887114254861261512181667882752441601296686099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18028548209799784028830585271675179267091209076802693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2575506887114254861261512181667882752441601296686099 + (198126453496448075202974692563457942056310471508 : Int) * 7) * (18028548209799784028830585271675179267091209076802693 : Int) = (2576893772288729997787933004515826958035995469986655 : Int) * 7 * 2575506887114254861261512181667882752441601296686099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH4)) = N3.frac (2576893772288729997787933004515826958035995469986655) (18028548209799784028830585271675179267091209076802693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18028548209799784028830585271675179267091209076802693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18028548209799784028830585271675179267091209076802693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2576893772288729997787933004515826958035995469986655 : Int) * 18028548209799784028830585271675179267091209076802693 = (2576893772288729997787933004515826958035995469986655 : Int) * 18028548209799784028830585271675179267091209076802693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH4)) = q11EdgeS005G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 3 2 q11EdgeS005G018082P00LogH4 q11EdgeS005G018082P00LogH3 q11EdgeS005G018082P00LogH4_exact hBridge32
theorem q11EdgeS005G018082P00LogH2_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 2 4 = q11EdgeS005G018082P00LogH2 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH2 = N3.frac (92000297021696568265831526647353608842100042469767720232674045201143663092832) (459774118469818930173549759564638781065526847307300923055459276977982172262785) := by simp only [q11EdgeS005G018082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH3 = N3.frac (2576893772288729997787933004515826958035995469986655) (18028548209799784028830585271675179267091209076802693) := by simp only [q11EdgeS005G018082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18028548209799784028830585271675179267091209076802693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (91954823693963786034709951912927756213105369461460184611091855395596434452557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (2576893772288729997787933004515826958035995469986655 : Int) * (91954823693963786034709951912927756213105369461460184611091855395596434452557 : Int) = (9094665546556446224314946885170525798934601661507124316437961109445728055 : Int) * 5100511845095761594174249 * 18028548209799784028830585271675179267091209076802693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH3) = N3.frac (9094665546556446224314946885170525798934601661507124316437961109445728055) (91954823693963786034709951912927756213105369461460184611091855395596434452557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (91954823693963786034709951912927756213105369461460184611091855395596434452557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (459774118469818930173549759564638781065526847307300923055459276977982172262785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 91954823693963786034709951912927756213105369461460184611091855395596434452557 + (9094665546556446224314946885170525798934601661507124316437961109445728055 : Int) * 5) * (459774118469818930173549759564638781065526847307300923055459276977982172262785 : Int) = (92000297021696568265831526647353608842100042469767720232674045201143663092832 : Int) * 5 * 91954823693963786034709951912927756213105369461460184611091855395596434452557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH3)) = N3.frac (92000297021696568265831526647353608842100042469767720232674045201143663092832) (459774118469818930173549759564638781065526847307300923055459276977982172262785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459774118469818930173549759564638781065526847307300923055459276977982172262785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (459774118469818930173549759564638781065526847307300923055459276977982172262785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92000297021696568265831526647353608842100042469767720232674045201143663092832 : Int) * 459774118469818930173549759564638781065526847307300923055459276977982172262785 = (92000297021696568265831526647353608842100042469767720232674045201143663092832 : Int) * 459774118469818930173549759564638781065526847307300923055459276977982172262785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH3)) = q11EdgeS005G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 2 3 q11EdgeS005G018082P00LogH3 q11EdgeS005G018082P00LogH2 q11EdgeS005G018082P00LogH3_exact hBridge32
theorem q11EdgeS005G018082P00LogH1_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 1 5 = q11EdgeS005G018082P00LogH1 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH1 = N3.frac (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147) (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465) := by simp only [q11EdgeS005G018082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH2 = N3.frac (92000297021696568265831526647353608842100042469767720232674045201143663092832) (459774118469818930173549759564638781065526847307300923055459276977982172262785) := by simp only [q11EdgeS005G018082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (459774118469818930173549759564638781065526847307300923055459276977982172262785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (92000297021696568265831526647353608842100042469767720232674045201143663092832 : Int) * (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) = (324697874857696460410344930729871081050504986992155084222453644385747735713931482477832032059568992 : Int) * 5100511845095761594174249 * 459774118469818930173549759564638781065526847307300923055459276977982172262785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH2) = N3.frac (324697874857696460410344930729871081050504986992155084222453644385747735713931482477832032059568992) (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 + (324697874857696460410344930729871081050504986992155084222453644385747735713931482477832032059568992 : Int) * 3) * (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) = (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147 : Int) * 3 * 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH2)) = N3.frac (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147) (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147 : Int) * 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 = (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147 : Int) * 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH2)) = q11EdgeS005G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 1 4 q11EdgeS005G018082P00LogH2 q11EdgeS005G018082P00LogH1 q11EdgeS005G018082P00LogH2_exact hBridge32
theorem q11EdgeS005G018082P00LogH0_exact : hsum (q11EdgeS005G018082P00LogY ^ 2) 0 6 = q11EdgeS005G018082P00LogH0 := by
  have hBridge1 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge8 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P00LogH0 = N3.frac (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292) (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785) := by simp only [q11EdgeS005G018082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P00LogH1 = N3.frac (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147) (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465) := by simp only [q11EdgeS005G018082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3529313332337638787881 : Int) * (782019143649448840093793123720857686530756782860267263528766575640134375446432312969787263370028910147 : Int) * (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) = (2759990589825262921556497727140938184192359799676116926445792995976270230908709086181561076212668488785925852209960541528507 : Int) * 5100511845095761594174249 * 2345083337323773430900148336370383446349118833619825325333632365987245883132155144461928294013908023465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH1) = N3.frac (2759990589825262921556497727140938184192359799676116926445792995976270230908709086181561076212668488785925852209960541528507) (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 + (2759990589825262921556497727140938184192359799676116926445792995976270230908709086181561076212668488785925852209960541528507 : Int) * 1) * (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) = (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292 : Int) * 1 * 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH1)) = N3.frac (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292) (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292 : Int) * 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 = (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292 : Int) * 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P00LogY ^ 2) * q11EdgeS005G018082P00LogH1)) = q11EdgeS005G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 0 5 q11EdgeS005G018082P00LogH1 q11EdgeS005G018082P00LogH0 q11EdgeS005G018082P00LogH1_exact hBridge32
theorem q11EdgeS005G018082P00LogP0_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P00LogP0 := by
  have hBridge1 : q11EdgeS005G018082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P00LogP1_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P00LogP1 := by
  have hBridge1 : q11EdgeS005G018082P00LogP1 = N3.frac (3529313332337638787881) (5100511845095761594174249) := by simp only [q11EdgeS005G018082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3529313332337638787881 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 1 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP0 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3529313332337638787881 : Int) * 5100511845095761594174249 = (3529313332337638787881 : Int) * 5100511845095761594174249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP0 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 0 q11EdgeS005G018082P00LogP0 q11EdgeS005G018082P00LogP1 q11EdgeS005G018082P00LogP0_exact hBridge19
theorem q11EdgeS005G018082P00LogP2_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P00LogP2 := by
  have hBridge1 : q11EdgeS005G018082P00LogP2 = N3.frac (12456052597816208375051466610065750912470161) (26015221081962170315772850319877603560016174714001) := by simp only [q11EdgeS005G018082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP1 = N3.frac (3529313332337638787881) (5100511845095761594174249) := by simp only [q11EdgeS005G018082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26015221081962170315772850319877603560016174714001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3529313332337638787881 : Int) * (3529313332337638787881 : Int) * (26015221081962170315772850319877603560016174714001 : Int) = (12456052597816208375051466610065750912470161 : Int) * 5100511845095761594174249 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP1 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (12456052597816208375051466610065750912470161) (26015221081962170315772850319877603560016174714001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26015221081962170315772850319877603560016174714001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26015221081962170315772850319877603560016174714001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12456052597816208375051466610065750912470161 : Int) * 26015221081962170315772850319877603560016174714001 = (12456052597816208375051466610065750912470161 : Int) * 26015221081962170315772850319877603560016174714001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP1 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 1 q11EdgeS005G018082P00LogP1 q11EdgeS005G018082P00LogP2 q11EdgeS005G018082P00LogP1_exact hBridge19
theorem q11EdgeS005G018082P00LogP3_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P00LogP3 := by
  have hBridge1 : q11EdgeS005G018082P00LogP3 = N3.frac (43961312501771624804667843076425597919186048481284946887620918841) (132690943281333024581111041721396473611984660117547163940969488305333960249) := by simp only [q11EdgeS005G018082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP2 = N3.frac (12456052597816208375051466610065750912470161) (26015221081962170315772850319877603560016174714001) := by simp only [q11EdgeS005G018082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (26015221081962170315772850319877603560016174714001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132690943281333024581111041721396473611984660117547163940969488305333960249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12456052597816208375051466610065750912470161 : Int) * (3529313332337638787881 : Int) * (132690943281333024581111041721396473611984660117547163940969488305333960249 : Int) = (43961312501771624804667843076425597919186048481284946887620918841 : Int) * 26015221081962170315772850319877603560016174714001 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP2 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (43961312501771624804667843076425597919186048481284946887620918841) (132690943281333024581111041721396473611984660117547163940969488305333960249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132690943281333024581111041721396473611984660117547163940969488305333960249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132690943281333024581111041721396473611984660117547163940969488305333960249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43961312501771624804667843076425597919186048481284946887620918841 : Int) * 132690943281333024581111041721396473611984660117547163940969488305333960249 = (43961312501771624804667843076425597919186048481284946887620918841 : Int) * 132690943281333024581111041721396473611984660117547163940969488305333960249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP2 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 2 q11EdgeS005G018082P00LogP2 q11EdgeS005G018082P00LogP3 q11EdgeS005G018082P00LogP2_exact hBridge19
theorem q11EdgeS005G018082P00LogP4_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P00LogP4 := by
  have hBridge1 : q11EdgeS005G018082P00LogP4 = N3.frac (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921) (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001) := by simp only [q11EdgeS005G018082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP3 = N3.frac (43961312501771624804667843076425597919186048481284946887620918841) (132690943281333024581111041721396473611984660117547163940969488305333960249) := by simp only [q11EdgeS005G018082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (132690943281333024581111041721396473611984660117547163940969488305333960249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43961312501771624804667843076425597919186048481284946887620918841 : Int) * (3529313332337638787881 : Int) * (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 : Int) = (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921 : Int) * 132690943281333024581111041721396473611984660117547163940969488305333960249 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP3 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921) (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921 : Int) * 676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 = (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921 : Int) * 676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP3 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 3 q11EdgeS005G018082P00LogP3 q11EdgeS005G018082P00LogP4 q11EdgeS005G018082P00LogP3_exact hBridge19
theorem q11EdgeS005G018082P00LogP5_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P00LogP5 := by
  have hBridge1 : q11EdgeS005G018082P00LogP5 = N3.frac (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401) (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249) := by simp only [q11EdgeS005G018082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP4 = N3.frac (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921) (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001) := by simp only [q11EdgeS005G018082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155153246319563913309172137465440721569397836420911968744739565008139078773294715365921 : Int) * (3529313332337638787881 : Int) * (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 : Int) = (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401 : Int) * 676791727943368955526738336614829277445633141015822604713891014714933876805816780508493014145428001 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP4 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401) (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401 : Int) * 3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 = (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401 : Int) * 3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP4 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 4 q11EdgeS005G018082P00LogP4 q11EdgeS005G018082P00LogP5 q11EdgeS005G018082P00LogP4_exact hBridge19
theorem q11EdgeS005G018082P00LogP6_exact : (q11EdgeS005G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P00LogP6 := by
  have hBridge1 : q11EdgeS005G018082P00LogP6 = N3.frac (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281) (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001) := by simp only [q11EdgeS005G018082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P00LogP5 = N3.frac (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401) (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249) := by simp only [q11EdgeS005G018082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge10 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge9.trans hBridge8
  have hInt11 : (3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (547584420791102605691293246705934471983985060050429272401397284098685163049158524962573447847704471815203401 : Int) * (3529313332337638787881 : Int) * (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 : Int) = (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281 : Int) * 3451984225037981501661208734833293602130966423338617992450480037630089727600009572953920898221486261454426977409820277746249 * 5100511845095761594174249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P00LogP5 * (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281) (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281 : Int) * 17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 = (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281 : Int) * 17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P00LogP5 * (q11EdgeS005G018082P00LogY ^ 2)) = q11EdgeS005G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00LogY ^ 2) 5 q11EdgeS005G018082P00LogP5 q11EdgeS005G018082P00LogP6 q11EdgeS005G018082P00LogP5_exact hBridge19
def q11EdgeS005G018082P00LogPositive : QI := ⟨((57858643959 : Rat) / 1099511627776), ((57858643961 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P00LogPositive_exact : logPos q11EdgeS005G018082P00LogArgument q11EdgeS005G018082P00LogK = q11EdgeS005G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P00LogArgument q11EdgeS005G018082P00LogK q11EdgeS005G018082P00LogDown q11EdgeS005G018082P00LogUp q11EdgeS005G018082P00LogY q11EdgeS005G018082P00LogH0 q11EdgeS005G018082P00LogP6 q11EdgeS005G018082P00LogPositive
    q11EdgeS005G018082P00LogDown_exact q11EdgeS005G018082P00LogUp_exact q11EdgeS005G018082P00LogY_exact q11EdgeS005G018082P00LogH0_exact q11EdgeS005G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00LogDown = N3.frac (1158919651917) (1099511627776) := by simp only [q11EdgeS005G018082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P00LogUp = N3.frac (579459825959) (549755813888) := by simp only [q11EdgeS005G018082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P00LogY = N3.frac (59408024141) (2258431279693) := by simp only [q11EdgeS005G018082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P00LogH0 = N3.frac (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292) (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785) := by simp only [q11EdgeS005G018082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P00LogP6 = N3.frac (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281) (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001) := by simp only [q11EdgeS005G018082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1158919651917 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2258431279693 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2258431279693 ≤ (59408024141 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59408024141 : Int) * (11963885330346431166177644763924503269567991016667987460767359123384237176364941879371517473413662564428375402577237222932281292 : Int) * (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) = (710750788525376542613476302829749136139928640959082932451152561186827359792358141795765019968362191306788893781719102557044765803338670172 : Int) * 2258431279693 * 11961125339756605903256088266197362331383798656868311343840913330388260906134033170285335912337449895939589476725027262390752785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0) = N3.frac (710750788525376542613476302829749136139928640959082932451152561186827359792358141795765019968362191306788893781719102557044765803338670172) (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (710750788525376542613476302829749136139928640959082932451152561186827359792358141795765019968362191306788893781719102557044765803338670172 : Int) * (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) = (1421501577050753085226952605659498272279857281918165864902305122373654719584716283591530039936724382613577787563438205114089531606677340344 : Int) * 1 * 27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) = N3.frac (1421501577050753085226952605659498272279857281918165864902305122373654719584716283591530039936724382613577787563438205114089531606677340344) (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39763943049007216927848086772946390047111710346459862155175700426942572652657690987898956227452271388917931003312277663850548145652221939411677913648121163685693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59408024141 : Int) * (1932596996878422153344647670815928559384571774094887092328751026465409694713794407569622004903491277795149509593030736141108783281 : Int) * (39763943049007216927848086772946390047111710346459862155175700426942572652657690987898956227452271388917931003312277663850548145652221939411677913648121163685693 : Int) = (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 2258431279693 * 17606886428889937736567878947404912353129034963981935234760897636882787165071813319719873396637630931894320778006508191251471756256592305337912142001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) = N3.frac (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621) (39763943049007216927848086772946390047111710346459862155175700426942572652657690987898956227452271388917931003312277663850548145652221939411677913648121163685693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2258431279693 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (59408024141 : Int) * (59408024141 : Int) * (5100511845095761594174249 : Int) = (3529313332337638787881 : Int) * 2258431279693 * 2258431279693 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) = N3.frac (3529313332337638787881) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P00LogY ^ 2) = (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogY) := pow_two q11EdgeS005G018082P00LogY
  have hBridge38 : (q11EdgeS005G018082P00LogY ^ 2) = N3.frac (3529313332337638787881) (5100511845095761594174249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5100511845095761594174249 - (3529313332337638787881 : Int) * 1) * (5100511845095761594174249 : Int) = (5096982531763423955386368 : Int) * 1 * 5100511845095761594174249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2)) = N3.frac (5096982531763423955386368) (5100511845095761594174249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39763943049007216927848086772946390047111710346459862155175700426942572652657690987898956227452271388917931003312277663850548145652221939411677913648121163685693 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5100511845095761594174249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39736428278213357338000286471290523273996779956761055493114430198600361155118107677323731483248282042799964355399061117548469644924965190642405947106830084734976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5096982531763423955386368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 5100511845095761594174249 * (39736428278213357338000286471290523273996779956761055493114430198600361155118107677323731483248282042799964355399061117548469644924965190642405947106830084734976 : Int) = (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 39763943049007216927848086772946390047111710346459862155175700426942572652657690987898956227452271388917931003312277663850548145652221939411677913648121163685693 * (5096982531763423955386368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))) = N3.frac (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621) (39736428278213357338000286471290523273996779956761055493114430198600361155118107677323731483248282042799964355399061117548469644924965190642405947106830084734976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39736428278213357338000286471290523273996779956761055493114430198600361155118107677323731483248282042799964355399061117548469644924965190642405947106830084734976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * (19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 : Int) = (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 1 * 39736428278213357338000286471290523273996779956761055493114430198600361155118107677323731483248282042799964355399061117548469644924965190642405947106830084734976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2)))) = N3.frac (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621) (19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((579459825959 : Int) * 1099511627776 - (1158919651917 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1158919651917 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1158919651917 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1158919651917 : Int) = (1 : Int) * 1099511627776 * (1158919651917 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) / q11EdgeS005G018082P00LogDown) = N3.frac (1) (1158919651917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1421501577050753085226952605659498272279857281918165864902305122373654719584716283591530039936724382613577787563438205114089531606677340344 : Int) * 19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 - (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005) * (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) = (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059 : Int) * 27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 * 19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) = N3.frac (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059) (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059 : Int) * 1 + (0 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) * (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) = (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogK : Rat) * L2.lo)) = N3.frac (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059) (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1421501577050753085226952605659498272279857281918165864902305122373654719584716283591530039936724382613577787563438205114089531606677340344 : Int) * 19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 + (114811769045377404927888032720972105023249992058376250805735736888635589045012538250606897205551430206437179318607081058025991779664785186621 : Int) * 27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005) * (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) = (402520483727880407396212391015012080168248608586076378568912096920264119581254412669253304148333807903798125591389339702143971545486877071989850967732400694295229 : Int) * 27013379607634880879240925578521470644968306336158554992050582426558662582785048286146820966452636635335116746541179558881460302837153695005 * 19868214139106678669000143235645261636998389978380527746557215099300180577559053838661865741624141021399982177699530558774234822462482595321202973553415042367488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) = N3.frac (402520483727880407396212391015012080168248608586076378568912096920264119581254412669253304148333807903798125591389339702143971545486877071989850967732400694295229) (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1158919651917 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((402520483727880407396212391015012080168248608586076378568912096920264119581254412669253304148333807903798125591389339702143971545486877071989850967732400694295229 : Int) * 1158919651917 + (1 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) * (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) = (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 * 1158919651917 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) / q11EdgeS005G018082P00LogDown)) = N3.frac (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869) (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869 : Int) * 1 + (0 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) * (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Int) = (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) / q11EdgeS005G018082P00LogDown)) + ((q11EdgeS005G018082P00LogK : Rat) * L2.hi)) = N3.frac (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869) (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Nat) := by decide +kernel
  have hInt113 : (57858643959 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 ≤ (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (402520483727880407307807328850071478373774823390927857701009603035314406460837895265003900583674153450830814743114738443187343470159424657309837297390516100597059 : Int) * 1099511627776 < ((57858643959 : Int)+1) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogK : Rat) * L2.lo))) = N3.frac (57858643959) 1099511627776 := root129_rdn_cert (57858643959 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 : Nat) := by decide +kernel
  have hInt117 : ((57858643961 : Int)-1) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 < (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (402520483734480746281572753697903201983830167851012934809711987463850241053244273795998089214248485715298566479239198798420524779842621973189940916675876381063869 : Int) * 1099511627776 ≤ (57858643961 : Int) * 7649262443556071287565055145723425730244380141676503182424527813230569522360235727884818310525294293238993138414319265128080406648055799198663144818064791311482880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) / q11EdgeS005G018082P00LogDown)) + ((q11EdgeS005G018082P00LogK : Rat) * L2.hi))) = N3.frac (57858643961) 1099511627776 := root129_rup_cert (57858643961 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P00LogPositive.lo = N3.frac (57858643959) (1099511627776) := by simp only [q11EdgeS005G018082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P00LogPositive.hi = N3.frac (57858643961) (1099511627776) := by simp only [q11EdgeS005G018082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (57858643959 : Int) * 1099511627776 = (57858643959 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogK : Rat) * L2.lo))) = q11EdgeS005G018082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (57858643961 : Int) * 1099511627776 = (57858643961 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P00LogY * q11EdgeS005G018082P00LogP6) / ((1 : Rat) - (q11EdgeS005G018082P00LogY ^ 2))))) + ((q11EdgeS005G018082P00LogUp - q11EdgeS005G018082P00LogDown) / q11EdgeS005G018082P00LogDown)) + ((q11EdgeS005G018082P00LogK : Rat) * L2.hi))) = q11EdgeS005G018082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P00LogValue : QI := ⟨((57858643959 : Rat) / 1099511627776), ((57858643961 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P00LogValue_exact : logI q11EdgeS005G018082P00LogArgument = q11EdgeS005G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P00LogArgument q11EdgeS005G018082P00LogK q11EdgeS005G018082P00LogPositive q11EdgeS005G018082P00LogValue q11EdgeS005G018082P00LogK_exact q11EdgeS005G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00LogArgument = N3.frac (409886092945839429290068743060250259423500881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (409886092945839429290068743060250259423500881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P00LogPositive.lo = N3.frac (57858643959) (1099511627776) := by simp only [q11EdgeS005G018082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P00LogPositive.hi = N3.frac (57858643961) (1099511627776) := by simp only [q11EdgeS005G018082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P00LogValue.lo = N3.frac (57858643959) (1099511627776) := by simp only [q11EdgeS005G018082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P00LogValue.hi = N3.frac (57858643961) (1099511627776) := by simp only [q11EdgeS005G018082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (57858643959 : Int) * 1099511627776 = (57858643959 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P00LogPositive.lo = q11EdgeS005G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57858643961 : Int) * 1099511627776 = (57858643961 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P00LogPositive.hi = q11EdgeS005G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P00AtanMagnitude : Rat := ((543454844769126417151 : Rat) / 2182883177550000000000)
def q11EdgeS005G018082P00AtanReduced : Rat := ((543454844769126417151 : Rat) / 2182883177550000000000)
def q11EdgeS005G018082P00AtanRatio : Rat := ((-9063798473494331396 : Rat) / 9274987554969126417151)
def q11EdgeS005G018082P00AtanDown : Rat := ((-1074476031 : Rat) / 1099511627776)
def q11EdgeS005G018082P00AtanUp : Rat := ((-537238015 : Rat) / 549755813888)
def q11EdgeS005G018082P00AtanIndex : Nat := 1
theorem q11EdgeS005G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P00AtanArgument = q11EdgeS005G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P00AtanArgument = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2182883177550000000000 ≤ (543454844769126417151 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P00AtanMagnitude = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (543454844769126417151 : Int) * 2182883177550000000000 = (543454844769126417151 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P00AtanArgument = q11EdgeS005G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P00AtanMagnitude = q11EdgeS005G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P00AtanMagnitude = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (543454844769126417151 : Int) * 1 ≤ (1 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P00AtanReduced = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (543454844769126417151 : Int) * 2182883177550000000000 = (543454844769126417151 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P00AtanMagnitude = q11EdgeS005G018082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P00AtanIndex_exact : atIdx q11EdgeS005G018082P00AtanReduced = q11EdgeS005G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P00AtanReduced = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2182883177550000000000 ≤ (543454844769126417151 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (543454844769126417151 : Int) * 8 < (3 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082P00AtanIndex]
theorem q11EdgeS005G018082P00AtanRatio_exact : (q11EdgeS005G018082P00AtanReduced - (q11EdgeS005G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P00AtanReduced * ((q11EdgeS005G018082P00AtanIndex : Rat) / 4)) = q11EdgeS005G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P00AtanReduced = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((543454844769126417151 : Int) * 4 - (1 : Int) * 2182883177550000000000) * (2182883177550000000000 : Int) = (-2265949618373582849 : Int) * 2182883177550000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P00AtanReduced - ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2265949618373582849) (2182883177550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8731532710200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (543454844769126417151 : Int) * (1 : Int) * (8731532710200000000000 : Int) = (543454844769126417151 : Int) * 2182883177550000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P00AtanReduced * ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (543454844769126417151) (8731532710200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8731532710200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8731532710200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8731532710200000000000 + (543454844769126417151 : Int) * 1) * (8731532710200000000000 : Int) = (9274987554969126417151 : Int) * 1 * 8731532710200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P00AtanReduced * ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9274987554969126417151) (8731532710200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182883177550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8731532710200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9274987554969126417151 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9274987554969126417151 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2265949618373582849 : Int) * 8731532710200000000000 * (9274987554969126417151 : Int) = (-9063798473494331396 : Int) * 2182883177550000000000 * (9274987554969126417151 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P00AtanReduced - ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P00AtanReduced * ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9063798473494331396) (9274987554969126417151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P00AtanRatio = N3.frac (-9063798473494331396) (9274987554969126417151) := by simp only [q11EdgeS005G018082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9274987554969126417151 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9274987554969126417151 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-9063798473494331396 : Int) * 9274987554969126417151 = (-9063798473494331396 : Int) * 9274987554969126417151 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P00AtanReduced - ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P00AtanReduced * ((q11EdgeS005G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P00AtanDown_exact : rdn q11EdgeS005G018082P00AtanRatio = q11EdgeS005G018082P00AtanDown := by
  have hBridge1 : q11EdgeS005G018082P00AtanRatio = N3.frac (-9063798473494331396) (9274987554969126417151) := by simp only [q11EdgeS005G018082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9274987554969126417151 : Nat) := by decide +kernel
  have hInt3 : (-1074476031 : Int) * 9274987554969126417151 ≤ (-9063798473494331396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9063798473494331396 : Int) * 1099511627776 < ((-1074476031 : Int)+1) * 9274987554969126417151 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P00AtanRatio) = N3.frac (-1074476031) 1099511627776 := root129_rdn_cert (-1074476031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1074476031 : Int) * 1099511627776 = (-1074476031 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P00AtanRatio) = q11EdgeS005G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P00AtanUp_exact : rup q11EdgeS005G018082P00AtanRatio = q11EdgeS005G018082P00AtanUp := by
  have hBridge1 : q11EdgeS005G018082P00AtanRatio = N3.frac (-9063798473494331396) (9274987554969126417151) := by simp only [q11EdgeS005G018082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9274987554969126417151 : Nat) := by decide +kernel
  have hInt3 : ((-1074476030 : Int)-1) * 9274987554969126417151 < (-9063798473494331396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9063798473494331396 : Int) * 1099511627776 ≤ (-1074476030 : Int) * 9274987554969126417151 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P00AtanRatio) = N3.frac (-1074476030) 1099511627776 := root129_rup_cert (-1074476030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P00AtanUp = N3.frac (-537238015) (549755813888) := by simp only [q11EdgeS005G018082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1074476030 : Int) * 549755813888 = (-537238015 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P00AtanRatio) = q11EdgeS005G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P00AtanH0 : Rat := ((994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G018082P00AtanH1 : Rat := ((822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G018082P00AtanH2 : Rat := ((136047131186405492478857345623259358902869111704692900262419590343928358877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G018082P00AtanH3 : Rat := ((16076506069631823895005757006373428586806166048775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G018082P00AtanH4 : Rat := ((13298173625272250180151287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P00AtanP1 : Rat := ((1154498741193512961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P00AtanP2 : Rat := ((1332867343417406020720811468074987521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P00AtanP3 : Rat := ((1538793670153336994652902850399846368095158866226759681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P00AtanP4 : Rat := ((1776535355148573356754929638648058376385497783888971594193004784305725441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P00AtanP5 : Rat := ((2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P00AtanP6 : Rat := ((2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P00AtanH6_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 6 0 = q11EdgeS005G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P00AtanH5_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 5 1 = q11EdgeS005G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1154498741193512961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH6)) = q11EdgeS005G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 5 0 q11EdgeS005G018082P00AtanH6 q11EdgeS005G018082P00AtanH5 q11EdgeS005G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff04a0ebfc4d6063 : q11EdgeS005G018082P00AtanH4 = N3.frac (13298173625272250180151287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanH4_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 4 2 = q11EdgeS005G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH4 = N3.frac (13298173625272250180151287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff04a0ebfc4d6063
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1154498741193512961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1154498741193512961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH5) = N3.frac (-1154498741193512961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1154498741193512961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298173625272250180151287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH5)) = N3.frac (13298173625272250180151287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298173625272250180151287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298173625272250180151287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH5)) = q11EdgeS005G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 4 1 q11EdgeS005G018082P00AtanH5 q11EdgeS005G018082P00AtanH4 q11EdgeS005G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87119b44d5d0acf2 : q11EdgeS005G018082P00AtanH3 = N3.frac (16076506069631823895005757006373428586806166048775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanH3_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 3 3 = q11EdgeS005G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH3 = N3.frac (16076506069631823895005757006373428586806166048775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87119b44d5d0acf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH4 = N3.frac (13298173625272250180151287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff04a0ebfc4d6063
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1154498741193512961 : Int) * (13298173625272250180151287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1705858301172176396593357954947058441703423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH4) = N3.frac (-1705858301172176396593357954947058441703423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1705858301172176396593357954947058441703423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076506069631823895005757006373428586806166048775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH4)) = N3.frac (16076506069631823895005757006373428586806166048775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076506069631823895005757006373428586806166048775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076506069631823895005757006373428586806166048775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH4)) = q11EdgeS005G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 3 2 q11EdgeS005G018082P00AtanH4 q11EdgeS005G018082P00AtanH3 q11EdgeS005G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c74b529d06ca8ea : q11EdgeS005G018082P00AtanH2 = N3.frac (136047131186405492478857345623259358902869111704692900262419590343928358877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanH2_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 2 4 = q11EdgeS005G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH2 = N3.frac (136047131186405492478857345623259358902869111704692900262419590343928358877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c74b529d06ca8ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH3 = N3.frac (16076506069631823895005757006373428586806166048775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87119b44d5d0acf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1154498741193512961 : Int) * (16076506069631823895005757006373428586806166048775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18560306020179811312386789073363169429670945951902588817431120672775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH3) = N3.frac (-18560306020179811312386789073363169429670945951902588817431120672775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18560306020179811312386789073363169429670945951902588817431120672775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047131186405492478857345623259358902869111704692900262419590343928358877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH3)) = N3.frac (136047131186405492478857345623259358902869111704692900262419590343928358877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047131186405492478857345623259358902869111704692900262419590343928358877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047131186405492478857345623259358902869111704692900262419590343928358877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH3)) = q11EdgeS005G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 2 3 q11EdgeS005G018082P00AtanH3 q11EdgeS005G018082P00AtanH2 q11EdgeS005G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c522f1e56e51c6a : q11EdgeS005G018082P00AtanH1 = N3.frac (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanH1_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 1 5 = q11EdgeS005G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH1 = N3.frac (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c522f1e56e51c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH2 = N3.frac (136047131186405492478857345623259358902869111704692900262419590343928358877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c74b529d06ca8ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1154498741193512961 : Int) * (136047131186405492478857345623259358902869111704692900262419590343928358877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-157066241697693860573762544436901705017986839763112230346016867391259539269553258955158904797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH2) = N3.frac (-157066241697693860573762544436901705017986839763112230346016867391259539269553258955158904797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-157066241697693860573762544436901705017986839763112230346016867391259539269553258955158904797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH2)) = N3.frac (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH2)) = q11EdgeS005G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 1 4 q11EdgeS005G018082P00AtanH2 q11EdgeS005G018082P00AtanH1 q11EdgeS005G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc952239357b1201 : q11EdgeS005G018082P00AtanH0 = N3.frac (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanH0_exact : hsum (-q11EdgeS005G018082P00AtanDown ^ 2) 0 6 = q11EdgeS005G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge8 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (-1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P00AtanH0 = N3.frac (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc952239357b1201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P00AtanH1 = N3.frac (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c522f1e56e51c6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1154498741193512961 : Int) * (822354537630825288640501635587644253416926187146792027092919980960952420646928803099063537993867369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-316469092836520393365049222124293073917878081881415177153609958282368902483199745664670160378937101598603901138823203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH1) = N3.frac (-316469092836520393365049222124293073917878081881415177153609958282368902483199745664670160378937101598603901138823203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-316469092836520393365049222124293073917878081881415177153609958282368902483199745664670160378937101598603901138823203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH1)) = N3.frac (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P00AtanDown ^ 2)) * q11EdgeS005G018082P00AtanH1)) = q11EdgeS005G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P00AtanDown ^ 2) 0 5 q11EdgeS005G018082P00AtanH1 q11EdgeS005G018082P00AtanH0 q11EdgeS005G018082P00AtanH1_exact hBridge33
theorem q11EdgeS005G018082P00AtanP0_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33a5c4dd95d464a9 : q11EdgeS005G018082P00AtanP1 = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP1_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP1 = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33a5c4dd95d464a9
  have hBridge2 : q11EdgeS005G018082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP0 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1154498741193512961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1154498741193512961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP0 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 0 q11EdgeS005G018082P00AtanP0 q11EdgeS005G018082P00AtanP1 q11EdgeS005G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_945c6a6438c4c1d3 : q11EdgeS005G018082P00AtanP2 = N3.frac (1332867343417406020720811468074987521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP2_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP2 = N3.frac (1332867343417406020720811468074987521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_945c6a6438c4c1d3
  have hBridge2 : q11EdgeS005G018082P00AtanP1 = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33a5c4dd95d464a9
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1154498741193512961 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1332867343417406020720811468074987521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP1 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (1332867343417406020720811468074987521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1332867343417406020720811468074987521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1332867343417406020720811468074987521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP1 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 1 q11EdgeS005G018082P00AtanP1 q11EdgeS005G018082P00AtanP2 q11EdgeS005G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_442d6823a70ce064 : q11EdgeS005G018082P00AtanP3 = N3.frac (1538793670153336994652902850399846368095158866226759681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP3_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP3 = N3.frac (1538793670153336994652902850399846368095158866226759681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_442d6823a70ce064
  have hBridge2 : q11EdgeS005G018082P00AtanP2 = N3.frac (1332867343417406020720811468074987521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_945c6a6438c4c1d3
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1332867343417406020720811468074987521 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1538793670153336994652902850399846368095158866226759681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP2 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (1538793670153336994652902850399846368095158866226759681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1538793670153336994652902850399846368095158866226759681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1538793670153336994652902850399846368095158866226759681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP2 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 2 q11EdgeS005G018082P00AtanP2 q11EdgeS005G018082P00AtanP3 q11EdgeS005G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_994a0fc2483802ba : q11EdgeS005G018082P00AtanP4 = N3.frac (1776535355148573356754929638648058376385497783888971594193004784305725441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP4_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP4 = N3.frac (1776535355148573356754929638648058376385497783888971594193004784305725441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_994a0fc2483802ba
  have hBridge2 : q11EdgeS005G018082P00AtanP3 = N3.frac (1538793670153336994652902850399846368095158866226759681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_442d6823a70ce064
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1538793670153336994652902850399846368095158866226759681 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1776535355148573356754929638648058376385497783888971594193004784305725441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP3 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (1776535355148573356754929638648058376385497783888971594193004784305725441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1776535355148573356754929638648058376385497783888971594193004784305725441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1776535355148573356754929638648058376385497783888971594193004784305725441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP3 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 3 q11EdgeS005G018082P00AtanP3 q11EdgeS005G018082P00AtanP4 q11EdgeS005G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00159a19c04be221 : q11EdgeS005G018082P00AtanP5 = N3.frac (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP5_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP5 = N3.frac (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00159a19c04be221
  have hBridge2 : q11EdgeS005G018082P00AtanP4 = N3.frac (1776535355148573356754929638648058376385497783888971594193004784305725441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_994a0fc2483802ba
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1776535355148573356754929638648058376385497783888971594193004784305725441 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP4 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP4 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 4 q11EdgeS005G018082P00AtanP4 q11EdgeS005G018082P00AtanP5 q11EdgeS005G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ce09d1f0db07f35 : q11EdgeS005G018082P00AtanP6 = N3.frac (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanP6_exact : (q11EdgeS005G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P00AtanP6 = N3.frac (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ce09d1f0db07f35
  have hBridge2 : q11EdgeS005G018082P00AtanP5 = N3.frac (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00159a19c04be221
  have hBridge3 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1074476031 : Int) * (-1074476031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1154498741193512961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P00AtanDown ^ 2) = (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanDown) := pow_two q11EdgeS005G018082P00AtanDown
  have hBridge10 : (q11EdgeS005G018082P00AtanDown ^ 2) = N3.frac (1154498741193512961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051007831204798425215697138554124123353007135473317942899879922925115342024337040340940801 : Int) * (1154498741193512961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P00AtanP5 * (q11EdgeS005G018082P00AtanDown ^ 2)) = N3.frac (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P00AtanP5 * (q11EdgeS005G018082P00AtanDown ^ 2)) = q11EdgeS005G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P00AtanDown ^ 2) 5 q11EdgeS005G018082P00AtanP5 q11EdgeS005G018082P00AtanP6 q11EdgeS005G018082P00AtanP5_exact hBridge19
def q11EdgeS005G018082P00AtanSeries : QI := ⟨((-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431 : Rat) / (5005 * 2 ^ 520)), ((-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G018082P00AtanShifted : QI := ⟨((399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G018082P00AtanPositive : QI := ⟨((399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G018082P00AtanValue : QI := ⟨((16767650811 : Rat) / 68719476736), ((134141206489 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_02bb0bcbb8d9a2be : q11EdgeS005G018082P00AtanSeries.lo = N3.frac (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d00e9e60d7a508ce : q11EdgeS005G018082P00AtanSeries.hi = N3.frac (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanSeries_exact : atser q11EdgeS005G018082P00AtanRatio = q11EdgeS005G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P00AtanRatio q11EdgeS005G018082P00AtanDown q11EdgeS005G018082P00AtanUp q11EdgeS005G018082P00AtanH0 q11EdgeS005G018082P00AtanP6 q11EdgeS005G018082P00AtanSeries
    q11EdgeS005G018082P00AtanDown_exact q11EdgeS005G018082P00AtanUp_exact q11EdgeS005G018082P00AtanH0_exact q11EdgeS005G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00AtanDown = N3.frac (-1074476031) (1099511627776) := by simp only [q11EdgeS005G018082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P00AtanUp = N3.frac (-537238015) (549755813888) := by simp only [q11EdgeS005G018082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P00AtanH0 = N3.frac (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc952239357b1201
  have hBridge7 : q11EdgeS005G018082P00AtanP6 = N3.frac (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ce09d1f0db07f35
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1074476031 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-1074476031 : Int) * (994165886594366970497135516171937447323862812361169171024626698658191052107581376732667796342692686165721122605606646126557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-1068207415983511529417256266285559661980815686214326789402101098430886147308268222681232641855812753284072640070136607477284489055267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) = N3.frac (-1068207415983511529417256266285559661980815686214326789402101098430886147308268222681232641855812753284072640070136607477284489055267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082P00AtanDown) = N3.frac (1074476031) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1074476031) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1074476031 : Int) * (2367885959303976893520933740569665477729611254339531663210191151693207390076572355534939560248383444927221761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) = N3.frac (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat)) = N3.frac (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-1068207415983511529417256266285559661980815686214326789402101098430886147308268222681232641855812753284072640070136607477284489055267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) - (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat))) = N3.frac (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-1068207415983511529417256266285559661980815686214326789402101098430886147308268222681232641855812753284072640070136607477284489055267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2544236707413564615066082500981277841508631591735671507884914907422636406149344250659502740520568418071508321616110591 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16787985836521793513069601496630082983241552097855875203550592591096729716650936445894837388271755382427623014994905119579469612988565600653303718910950399361 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) + (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat))) = N3.frac (-16787985836521793513069601496630082983241552097855875203550592591096729716650936445894837388271755382427623014994905119579469612988565600653303718910950399361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-537238015 : Int) * 1099511627776 - (-1074476031 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082P00AtanUp - q11EdgeS005G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-16787985836521793513069601496630082983241552097855875203550592591096729716650936445894837388271755382427623014994905119579469612988565600653303718910950399361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) + (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P00AtanUp - q11EdgeS005G018082P00AtanDown)) = N3.frac (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082P00AtanSeries.lo = N3.frac (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bb0bcbb8d9a2be
  have hBridge53 : q11EdgeS005G018082P00AtanSeries.hi = N3.frac (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00e9e60d7a508ce
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) - (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat))) = q11EdgeS005G018082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082P00AtanDown * q11EdgeS005G018082P00AtanH0) + (((-q11EdgeS005G018082P00AtanDown) * q11EdgeS005G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P00AtanUp - q11EdgeS005G018082P00AtanDown)) = q11EdgeS005G018082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d93cb7815a0e9a11 : q11EdgeS005G018082P00AtanShifted.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59bd8d7061ade568 : q11EdgeS005G018082P00AtanShifted.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanShifted_exact : atanS q11EdgeS005G018082P00AtanReduced = q11EdgeS005G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P00AtanReduced q11EdgeS005G018082P00AtanRatio q11EdgeS005G018082P00AtanIndex q11EdgeS005G018082P00AtanSeries q11EdgeS005G018082P00AtanShifted
    q11EdgeS005G018082P00AtanIndex_exact q11EdgeS005G018082P00AtanRatio_exact q11EdgeS005G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P00AtanSeries.lo = N3.frac (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bb0bcbb8d9a2be
  have hBridge9 : q11EdgeS005G018082P00AtanSeries.hi = N3.frac (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00e9e60d7a508ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-16787985836521793513069601496630082985200614362564319957151476116852313654612582771531304449343139861143053047729900192587286723189403282568365126555355554431 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082P00AtanSeries.lo) = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-16787985820897442018738060378565188848126754737584141499512411981046649133725950893101910459569623336594845699339971329316829465396848482378465850952968068481 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082P00AtanSeries.hi) = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P00AtanShifted.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93cb7815a0e9a11
  have hBridge21 : q11EdgeS005G018082P00AtanShifted.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59bd8d7061ade568
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082P00AtanSeries.lo) = q11EdgeS005G018082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082P00AtanSeries.hi) = q11EdgeS005G018082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_672995232a13cbbf : q11EdgeS005G018082P00AtanPositive.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4f2f346c62f3df7 : q11EdgeS005G018082P00AtanPositive.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P00AtanPositive_exact : atanP q11EdgeS005G018082P00AtanMagnitude = q11EdgeS005G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P00AtanMagnitude q11EdgeS005G018082P00AtanReduced q11EdgeS005G018082P00AtanShifted q11EdgeS005G018082P00AtanPositive
    q11EdgeS005G018082P00AtanReduced_exact q11EdgeS005G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00AtanMagnitude = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (543454844769126417151 : Int) * 1 ≤ (1 : Int) * 2182883177550000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P00AtanShifted.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93cb7815a0e9a11
  have hBridge10 : q11EdgeS005G018082P00AtanShifted.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59bd8d7061ade568
  have hBridge11 : q11EdgeS005G018082P00AtanPositive.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_672995232a13cbbf
  have hBridge12 : q11EdgeS005G018082P00AtanPositive.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f2f346c62f3df7
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P00AtanShifted.lo = q11EdgeS005G018082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P00AtanShifted.hi = q11EdgeS005G018082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P00AtanValue_exact : atanI q11EdgeS005G018082P00AtanArgument = q11EdgeS005G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P00AtanArgument q11EdgeS005G018082P00AtanMagnitude q11EdgeS005G018082P00AtanPositive q11EdgeS005G018082P00AtanValue
    q11EdgeS005G018082P00AtanMagnitude_exact q11EdgeS005G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00AtanArgument = N3.frac (543454844769126417151) (2182883177550000000000) := by simp only [q11EdgeS005G018082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2182883177550000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2182883177550000000000 ≤ (543454844769126417151 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P00AtanPositive.lo = N3.frac (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_672995232a13cbbf
  have hBridge10 : q11EdgeS005G018082P00AtanPositive.hi = N3.frac (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f2f346c62f3df7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (268282412976 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66461804167169473884769291611466553226238643023235574878730183289945877162661590739538425584966734919644141420923299252970650174110452233205186325593651257341681960784756736 rfl
  have hInt13 : (399755355843073946614816018713059321092089318413018228481387372309440143635859151030375796839775681378337443579977986178991294960168513433636728996239765882172062574006614961 : Int) * 1099511627776 < ((268282412976 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1571870195084849532056832151650746822458190701021318352257657146442169087937878023979538255624148295734374643984920516287142586727105186989985741732889036742658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS005G018082P00AtanPositive.lo) = N3.frac (268282412976) 1099511627776 := root129_rdn_cert (268282412976 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((268282412978 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66461807769899640554960955171568357509065132201269031605173741410238065465279533844264717251805592552152959194004447902889540303952374748658999504819702214178505175976640511 rfl
  have hInt17 : (399755355844564000891157443026320219277872539955794579600435737693830298292737233448021540936787131675256466936406181074824484475883818427711139894976812056052824007760299087 : Int) * 1099511627776 ≤ (268282412978 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1571870191482119365386640488090645018175364211843284895531213588321876899635260080874811963957309438101865826211839367637223696597263264474531928553662985785821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS005G018082P00AtanPositive.hi) = N3.frac (268282412978) 1099511627776 := root129_rup_cert (268282412978 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082P00AtanValue.lo = N3.frac (16767650811) (68719476736) := by simp only [q11EdgeS005G018082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082P00AtanValue.hi = N3.frac (134141206489) (549755813888) := by simp only [q11EdgeS005G018082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (268282412976 : Int) * 68719476736 = (16767650811 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082P00AtanPositive.lo) = q11EdgeS005G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (268282412978 : Int) * 549755813888 = (134141206489 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082P00AtanPositive.hi) = q11EdgeS005G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082P00 : EV := ⟨⟨((870800999 : Rat) / 549755813888), ((870801001 : Rat) / 549755813888)⟩, ⟨((57858643959 : Rat) / 2199023255552), ((57858643961 : Rat) / 2199023255552)⟩, ⟨((16767650811 : Rat) / 68719476736), ((134141206489 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082P00AtU_exact : edge q11EdgeS005G018082P00U q11EdgeS005G018082Y = q11EdgeS005G018082P00 := by
  refine q11Edge082_exact q11EdgeS005G018082P00U q11EdgeS005G018082Y q11EdgeS005G018082P00LogArgument q11EdgeS005G018082P00AtanArgument q11EdgeS005G018082P00LogValue q11EdgeS005G018082P00AtanValue q11EdgeS005G018082P00
    q11EdgeS005G018082P00LogArgument_exact q11EdgeS005G018082P00AtanArgument_exact q11EdgeS005G018082P00LogValue_exact q11EdgeS005G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P00U = N3.frac (4891093602922137754359) (19719906039674818205000) := by simp only [q11EdgeS005G018082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (4891093602922137754359 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P00LogValue.lo = N3.frac (57858643959) (1099511627776) := by simp only [q11EdgeS005G018082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P00LogValue.hi = N3.frac (57858643961) (1099511627776) := by simp only [q11EdgeS005G018082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (57858643959 : Int) * (2199023255552 : Int) = (57858643959 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) = N3.frac (57858643959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (57858643961 : Int) * (2199023255552 : Int) = (57858643961 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) = N3.frac (57858643961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P00AtanValue.lo = N3.frac (16767650811) (68719476736) := by simp only [q11EdgeS005G018082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P00AtanValue.hi = N3.frac (134141206489) (549755813888) := by simp only [q11EdgeS005G018082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((57858643959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2141164611593 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-2141164611593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4891093602922137754359 : Int) * (-2141164611593 : Int) * (43364531978545266004592856924160000 : Int) = (-10472636534565786054633329477683887 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-10472636534565786054633329477683887) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2117408788014905566630510592 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (16767650811 : Int) * (2117408788014905566630510592 : Int) = (514713134283250985058515625 : Int) * 3943981207934963641 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.lo) = N3.frac (514713134283250985058515625) (2117408788014905566630510592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2117408788014905566630510592 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-10472636534565786054633329477683887 : Int) * 2117408788014905566630510592 + (514713134283250985058515625 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (68688455555194119365070522316113 : Int) * 43364531978545266004592856924160000 * 2117408788014905566630510592 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.lo)) = N3.frac (68688455555194119365070522316113) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((57858643961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2141164611591 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2141164611591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4891093602922137754359 : Int) * (-2141164611591 : Int) * (43364531978545266004592856924160000 : Int) = (-10472636534556003867427485202175169 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10472636534556003867427485202175169) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (134141206489 : Int) * (16939270304119244533044084736 : Int) = (4117705074296704675152421875 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.hi) = N3.frac (4117705074296704675152421875) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10472636534556003867427485202175169 : Int) * 16939270304119244533044084736 + (4117705074296704675152421875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (68688455643560100962714797824831 : Int) * 43364531978545266004592856924160000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.hi)) = N3.frac (68688455643560100962714797824831) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt79 : (1741601998 : Int) * 43364531978545266004592856924160000 ≤ (68688455555194119365070522316113 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (68688455555194119365070522316113 : Int) * 1099511627776 < ((1741601998 : Int)+1) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.lo))) = N3.frac (1741601998) 1099511627776 := root129_rdn_cert (1741601998 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((1741602002 : Int)-1) * 43364531978545266004592856924160000 < (68688455643560100962714797824831 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (68688455643560100962714797824831 : Int) * 1099511627776 ≤ (1741602002 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.hi))) = N3.frac (1741602002) 1099511627776 := root129_rup_cert (1741602002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P00.g.lo = N3.frac (870800999) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1741601998 : Int) * 549755813888 = (870800999 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.lo))) = q11EdgeS005G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P00.g.hi = N3.frac (870801001) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1741602002 : Int) * 549755813888 = (870801001 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P00AtanValue.hi))) = q11EdgeS005G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P00.l.lo = N3.frac (57858643959) (2199023255552) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57858643959 : Int) * 2199023255552 = (57858643959 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.lo) = q11EdgeS005G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P00.l.hi = N3.frac (57858643961) (2199023255552) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (57858643961 : Int) * 2199023255552 = (57858643961 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P00LogValue.hi) = q11EdgeS005G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P00.a.lo = N3.frac (16767650811) (68719476736) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (16767650811 : Int) * 68719476736 = (16767650811 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P00AtanValue.lo = q11EdgeS005G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P00.a.hi = N3.frac (134141206489) (549755813888) := by simp only [q11EdgeS005G018082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (134141206489 : Int) * 549755813888 = (134141206489 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P00AtanValue.hi = q11EdgeS005G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P00_exact : edge (q11EdgeS005G018082X - pinnedEdge 0) q11EdgeS005G018082Y = q11EdgeS005G018082P00 := by
  rw [q11EdgeS005G018082P00U_exact]
  exact q11EdgeS005G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
