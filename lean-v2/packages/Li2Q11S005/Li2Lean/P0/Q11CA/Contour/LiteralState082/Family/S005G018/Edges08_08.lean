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

def q11EdgeS005G018082P08U : Rat := ((-14828812436752680450641 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082P08LogArgument : Rat := ((605856974597684539294367717803729138837310881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082P08AtanArgument : Rat := ((-14828812436752680450641 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082P08U_exact : q11EdgeS005G018082X - pinnedEdge 8 = q11EdgeS005G018082P08U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (40 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (-14828812436752680450641 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 8) = N3.frac (-14828812436752680450641) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P08U = N3.frac (-14828812436752680450641) (19719906039674818205000) := by simp only [q11EdgeS005G018082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-14828812436752680450641 : Int) * 19719906039674818205000 = (-14828812436752680450641 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 8) = q11EdgeS005G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P08LogArgument_exact : q11EdgeS005G018082P08U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P08LogArgument := by
  have hBridge1 : q11EdgeS005G018082P08U = N3.frac (-14828812436752680450641) (19719906039674818205000) := by simp only [q11EdgeS005G018082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14828812436752680450641 : Int) * (-14828812436752680450641 : Int) * (388874694213603372713468659599799422025000000 : Int) = (219893678284390968550165217803729138837310881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08U * q11EdgeS005G018082P08U) = N3.frac (219893678284390968550165217803729138837310881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08U ^ 2) = (q11EdgeS005G018082P08U * q11EdgeS005G018082P08U) := pow_two q11EdgeS005G018082P08U
  have hBridge8 : (q11EdgeS005G018082P08U ^ 2) = N3.frac (219893678284390968550165217803729138837310881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((219893678284390968550165217803729138837310881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P08U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P08LogArgument = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 = (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P08U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P08AtanArgument_exact : q11EdgeS005G018082P08U / q11EdgeS005G018082Y = q11EdgeS005G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P08U = N3.frac (-14828812436752680450641) (19719906039674818205000) := by simp only [q11EdgeS005G018082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14828812436752680450641 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (-14828812436752680450641 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08U / q11EdgeS005G018082Y) = N3.frac (-14828812436752680450641) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P08AtanArgument = N3.frac (-14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-14828812436752680450641 : Int) * 19645948597950000000000 = (-14828812436752680450641 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P08U / q11EdgeS005G018082Y) = q11EdgeS005G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P08LogK : Int := 1
def q11EdgeS005G018082P08LogDown : Rat := ((856505705117 : Rat) / 1099511627776)
def q11EdgeS005G018082P08LogUp : Rat := ((428252852559 : Rat) / 549755813888)
def q11EdgeS005G018082P08LogY : Rat := ((-243005922659 : Rat) / 1956017332893)
theorem q11EdgeS005G018082P08LogK_exact : logRed q11EdgeS005G018082P08LogArgument = q11EdgeS005G018082P08LogK := by
  have hBridge1 : q11EdgeS005G018082P08LogArgument = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (175686844363744415653529636602510009728151521 : Int) * 605856974597684539294367717803729138837310881 + (-273715676506236906083147246037949381180016582 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P08LogArgument.num = (605856974597684539294367717803729138837310881 : Int) ∧ q11EdgeS005G018082P08LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (175686844363744415653529636602510009728151521) (-273715676506236906083147246037949381180016582) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 605856974597684539294367717803729138837310881 := by decide +kernel
  have hInt6 : (605856974597684539294367717803729138837310881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 605856974597684539294367717803729138837310881 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (605856974597684539294367717803729138837310881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P08LogArgument / pow2z (0 : Int)) = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 388874694213603372713468659599799422025000000 < (605856974597684539294367717803729138837310881 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G018082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 605856974597684539294367717803729138837310881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G018082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G018082P08LogDown_exact : rdn (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK) = q11EdgeS005G018082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogArgument = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (605856974597684539294367717803729138837310881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK) = N3.frac (605856974597684539294367717803729138837310881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (777749388427206745426937319199598844050000000 : Nat) := by decide +kernel
  have hInt17 : (856505705117 : Int) * 777749388427206745426937319199598844050000000 ≤ (605856974597684539294367717803729138837310881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (605856974597684539294367717803729138837310881 : Int) * 1099511627776 < ((856505705117 : Int)+1) * 777749388427206745426937319199598844050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK)) = N3.frac (856505705117) 1099511627776 := root129_rdn_cert (856505705117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P08LogDown = N3.frac (856505705117) (1099511627776) := by simp only [q11EdgeS005G018082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856505705117 : Int) * 1099511627776 = (856505705117 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK)) = q11EdgeS005G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P08LogUp_exact : rup (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK) = q11EdgeS005G018082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogArgument = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (605856974597684539294367717803729138837310881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (605856974597684539294367717803729138837310881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK) = N3.frac (605856974597684539294367717803729138837310881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (777749388427206745426937319199598844050000000 : Nat) := by decide +kernel
  have hInt17 : ((856505705118 : Int)-1) * 777749388427206745426937319199598844050000000 < (605856974597684539294367717803729138837310881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (605856974597684539294367717803729138837310881 : Int) * 1099511627776 ≤ (856505705118 : Int) * 777749388427206745426937319199598844050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK)) = N3.frac (856505705118) 1099511627776 := root129_rup_cert (856505705118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P08LogUp = N3.frac (428252852559) (549755813888) := by simp only [q11EdgeS005G018082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856505705118 : Int) * 549755813888 = (428252852559 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P08LogArgument / pow2z q11EdgeS005G018082P08LogK)) = q11EdgeS005G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P08LogY_exact : logCoordinate q11EdgeS005G018082P08LogDown = q11EdgeS005G018082P08LogY := by
  have hBridge1 : q11EdgeS005G018082P08LogDown = N3.frac (856505705117) (1099511627776) := by simp only [q11EdgeS005G018082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((856505705117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-243005922659 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P08LogDown - (1 : Rat)) = N3.frac (-243005922659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((856505705117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1956017332893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P08LogDown + (1 : Rat)) = N3.frac (1956017332893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-243005922659 : Int) * 1099511627776 * (1956017332893 : Int) = (-243005922659 : Int) * 1099511627776 * (1956017332893 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P08LogDown - (1 : Rat)) / (q11EdgeS005G018082P08LogDown + (1 : Rat))) = N3.frac (-243005922659) (1956017332893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P08LogDown = ((q11EdgeS005G018082P08LogDown - (1 : Rat)) / (q11EdgeS005G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P08LogDown = N3.frac (-243005922659) (1956017332893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-243005922659 : Int) * 1956017332893 = (-243005922659 : Int) * 1956017332893 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P08LogDown = q11EdgeS005G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P08LogH0 : Rat := ((35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132 : Rat) / 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985)
def q11EdgeS005G018082P08LogH1 : Rat := ((3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787 : Rat) / 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265)
def q11EdgeS005G018082P08LogH2 : Rat := ((484511029268924072911045537008425658254340718502740478849054386218609035872 : Rat) / 2395821254381155299629153455416363808947974624227773099981243777953467427985)
def q11EdgeS005G018082P08LogH3 : Rat := ((18108749571649850955186670352640236999562364396655 : Rat) / 125238832761334269330637019227504499877770001875253)
def q11EdgeS005G018082P08LogH4 : Rat := ((526142083683734123258228 : Rat) / 4676226874706255219693771)
def q11EdgeS005G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P08LogP1 : Rat := ((59051878447351889630281 : Rat) / 3826003806577845179749449)
def q11EdgeS005G018082P08LogP2 : Rat := ((3487124348160822619157350591219113298872138961 : Rat) / 14638305127948161350334197052565461024674415803601)
def q11EdgeS005G018082P08LogP3 : Rat := ((205921243138394088211626225673018766235426322663665640800277945478041 : Rat) / 56006211141377656354967223633109803326056549657272617921639464939171965849)
def q11EdgeS005G018082P08LogP4 : Rat := ((12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521 : Rat) / 214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201)
def q11EdgeS005G018082P08LogP5 : Rat := ((718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401 : Rat) / 819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249)
def q11EdgeS005G018082P08LogP6 : Rat := ((42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681 : Rat) / 3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801)
theorem q11EdgeS005G018082P08LogH6_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 6 0 = q11EdgeS005G018082P08LogH6 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P08LogH5_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 5 1 = q11EdgeS005G018082P08LogH5 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3826003806577845179749449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH6)) = q11EdgeS005G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 5 0 q11EdgeS005G018082P08LogH6 q11EdgeS005G018082P08LogH5 q11EdgeS005G018082P08LogH6_exact hBridge32
theorem q11EdgeS005G018082P08LogH4_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 4 2 = q11EdgeS005G018082P08LogH4 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH4 = N3.frac (526142083683734123258228) (4676226874706255219693771) := by simp only [q11EdgeS005G018082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42086041872356296977243939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (1 : Int) * (42086041872356296977243939 : Int) = (59051878447351889630281 : Int) * 3826003806577845179749449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH5) = N3.frac (59051878447351889630281) (42086041872356296977243939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42086041872356296977243939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4676226874706255219693771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42086041872356296977243939 + (59051878447351889630281 : Int) * 9) * (4676226874706255219693771 : Int) = (526142083683734123258228 : Int) * 9 * 42086041872356296977243939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH5)) = N3.frac (526142083683734123258228) (4676226874706255219693771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4676226874706255219693771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4676226874706255219693771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (526142083683734123258228 : Int) * 4676226874706255219693771 = (526142083683734123258228 : Int) * 4676226874706255219693771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH5)) = q11EdgeS005G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 4 1 q11EdgeS005G018082P08LogH5 q11EdgeS005G018082P08LogH4 q11EdgeS005G018082P08LogH5_exact hBridge32
theorem q11EdgeS005G018082P08LogH3_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 3 3 = q11EdgeS005G018082P08LogH3 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH3 = N3.frac (18108749571649850955186670352640236999562364396655) (125238832761334269330637019227504499877770001875253) := by simp only [q11EdgeS005G018082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH4 = N3.frac (526142083683734123258228) (4676226874706255219693771) := by simp only [q11EdgeS005G018082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4676226874706255219693771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17891261823047752761519574175357785696824285982179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (526142083683734123258228 : Int) * (17891261823047752761519574175357785696824285982179 : Int) = (31069678371728313381013739611778757534011202068 : Int) * 3826003806577845179749449 * 4676226874706255219693771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH4) = N3.frac (31069678371728313381013739611778757534011202068) (17891261823047752761519574175357785696824285982179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17891261823047752761519574175357785696824285982179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (125238832761334269330637019227504499877770001875253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17891261823047752761519574175357785696824285982179 + (31069678371728313381013739611778757534011202068 : Int) * 7) * (125238832761334269330637019227504499877770001875253 : Int) = (18108749571649850955186670352640236999562364396655 : Int) * 7 * 17891261823047752761519574175357785696824285982179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH4)) = N3.frac (18108749571649850955186670352640236999562364396655) (125238832761334269330637019227504499877770001875253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125238832761334269330637019227504499877770001875253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125238832761334269330637019227504499877770001875253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18108749571649850955186670352640236999562364396655 : Int) * 125238832761334269330637019227504499877770001875253 = (18108749571649850955186670352640236999562364396655 : Int) * 125238832761334269330637019227504499877770001875253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH4)) = q11EdgeS005G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 3 2 q11EdgeS005G018082P08LogH4 q11EdgeS005G018082P08LogH3 q11EdgeS005G018082P08LogH4_exact hBridge32
theorem q11EdgeS005G018082P08LogH2_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 2 4 = q11EdgeS005G018082P08LogH2 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH2 = N3.frac (484511029268924072911045537008425658254340718502740478849054386218609035872) (2395821254381155299629153455416363808947974624227773099981243777953467427985) := by simp only [q11EdgeS005G018082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH3 = N3.frac (18108749571649850955186670352640236999562364396655) (125238832761334269330637019227504499877770001875253) := by simp only [q11EdgeS005G018082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125238832761334269330637019227504499877770001875253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (479164250876231059925830691083272761789594924845554619996248755590693485597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (18108749571649850955186670352640236999562364396655 : Int) * (479164250876231059925830691083272761789594924845554619996248755590693485597 : Int) = (1069355678538602597042969185030579292949158731437171770561126125583110055 : Int) * 3826003806577845179749449 * 125238832761334269330637019227504499877770001875253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH3) = N3.frac (1069355678538602597042969185030579292949158731437171770561126125583110055) (479164250876231059925830691083272761789594924845554619996248755590693485597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (479164250876231059925830691083272761789594924845554619996248755590693485597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2395821254381155299629153455416363808947974624227773099981243777953467427985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 479164250876231059925830691083272761789594924845554619996248755590693485597 + (1069355678538602597042969185030579292949158731437171770561126125583110055 : Int) * 5) * (2395821254381155299629153455416363808947974624227773099981243777953467427985 : Int) = (484511029268924072911045537008425658254340718502740478849054386218609035872 : Int) * 5 * 479164250876231059925830691083272761789594924845554619996248755590693485597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH3)) = N3.frac (484511029268924072911045537008425658254340718502740478849054386218609035872) (2395821254381155299629153455416363808947974624227773099981243777953467427985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2395821254381155299629153455416363808947974624227773099981243777953467427985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2395821254381155299629153455416363808947974624227773099981243777953467427985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (484511029268924072911045537008425658254340718502740478849054386218609035872 : Int) * 2395821254381155299629153455416363808947974624227773099981243777953467427985 = (484511029268924072911045537008425658254340718502740478849054386218609035872 : Int) * 2395821254381155299629153455416363808947974624227773099981243777953467427985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH3)) = q11EdgeS005G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 2 3 q11EdgeS005G018082P08LogH3 q11EdgeS005G018082P08LogH2 q11EdgeS005G018082P08LogH3_exact hBridge32
theorem q11EdgeS005G018082P08LogH1_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 1 5 = q11EdgeS005G018082P08LogH1 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH1 = N3.frac (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787) (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265) := by simp only [q11EdgeS005G018082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH2 = N3.frac (484511029268924072911045537008425658254340718502740478849054386218609035872) (2395821254381155299629153455416363808947974624227773099981243777953467427985) := by simp only [q11EdgeS005G018082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2395821254381155299629153455416363808947974624227773099981243777953467427985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (484511029268924072911045537008425658254340718502740478849054386218609035872 : Int) * (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) = (28611286406789858034971734956842720487490340326811468604678267318860979404102134366059083946440032 : Int) * 3826003806577845179749449 * 2395821254381155299629153455416363808947974624227773099981243777953467427985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH2) = N3.frac (28611286406789858034971734956842720487490340326811468604678267318860979404102134366059083946440032) (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 + (28611286406789858034971734956842720487490340326811468604678267318860979404102134366059083946440032 : Int) * 3) * (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) = (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787 : Int) * 3 * 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH2)) = N3.frac (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787) (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787 : Int) * 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 = (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787 : Int) * 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH2)) = q11EdgeS005G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 1 4 q11EdgeS005G018082P08LogH2 q11EdgeS005G018082P08LogH1 q11EdgeS005G018082P08LogH2_exact hBridge32
theorem q11EdgeS005G018082P08LogH0_exact : hsum (q11EdgeS005G018082P08LogY ^ 2) 0 6 = q11EdgeS005G018082P08LogH0 := by
  have hBridge1 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge8 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P08LogH0 = N3.frac (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132) (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985) := by simp only [q11EdgeS005G018082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P08LogH1 = N3.frac (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787) (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265) := by simp only [q11EdgeS005G018082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59051878447351889630281 : Int) * (3084085032787592562849518591822432226464461827328772245307765980967765079367316040582095798863416787 : Int) * (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) = (182121014477470183133093771546510058398190207818862920471865822140465182900150870629444667701907563343713460862193838927147 : Int) * 3826003806577845179749449 * 9166421239142408114443640570596768517930914461005882330109263140946712299889641718648110144750930265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH1) = N3.frac (182121014477470183133093771546510058398190207818862920471865822140465182900150870629444667701907563343713460862193838927147) (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 + (182121014477470183133093771546510058398190207818862920471865822140465182900150870629444667701907563343713460862193838927147 : Int) * 1) * (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) = (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132 : Int) * 1 * 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH1)) = N3.frac (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132) (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132 : Int) * 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 = (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132 : Int) * 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P08LogY ^ 2) * q11EdgeS005G018082P08LogH1)) = q11EdgeS005G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 0 5 q11EdgeS005G018082P08LogH1 q11EdgeS005G018082P08LogH0 q11EdgeS005G018082P08LogH1_exact hBridge32
theorem q11EdgeS005G018082P08LogP0_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P08LogP0 := by
  have hBridge1 : q11EdgeS005G018082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P08LogP1_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P08LogP1 := by
  have hBridge1 : q11EdgeS005G018082P08LogP1 = N3.frac (59051878447351889630281) (3826003806577845179749449) := by simp only [q11EdgeS005G018082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (59051878447351889630281 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP0 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59051878447351889630281 : Int) * 3826003806577845179749449 = (59051878447351889630281 : Int) * 3826003806577845179749449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP0 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 0 q11EdgeS005G018082P08LogP0 q11EdgeS005G018082P08LogP1 q11EdgeS005G018082P08LogP0_exact hBridge19
theorem q11EdgeS005G018082P08LogP2_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P08LogP2 := by
  have hBridge1 : q11EdgeS005G018082P08LogP2 = N3.frac (3487124348160822619157350591219113298872138961) (14638305127948161350334197052565461024674415803601) := by simp only [q11EdgeS005G018082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP1 = N3.frac (59051878447351889630281) (3826003806577845179749449) := by simp only [q11EdgeS005G018082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14638305127948161350334197052565461024674415803601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59051878447351889630281 : Int) * (59051878447351889630281 : Int) * (14638305127948161350334197052565461024674415803601 : Int) = (3487124348160822619157350591219113298872138961 : Int) * 3826003806577845179749449 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP1 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (3487124348160822619157350591219113298872138961) (14638305127948161350334197052565461024674415803601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14638305127948161350334197052565461024674415803601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14638305127948161350334197052565461024674415803601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3487124348160822619157350591219113298872138961 : Int) * 14638305127948161350334197052565461024674415803601 = (3487124348160822619157350591219113298872138961 : Int) * 14638305127948161350334197052565461024674415803601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP1 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 1 q11EdgeS005G018082P08LogP1 q11EdgeS005G018082P08LogP2 q11EdgeS005G018082P08LogP1_exact hBridge19
theorem q11EdgeS005G018082P08LogP3_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P08LogP3 := by
  have hBridge1 : q11EdgeS005G018082P08LogP3 = N3.frac (205921243138394088211626225673018766235426322663665640800277945478041) (56006211141377656354967223633109803326056549657272617921639464939171965849) := by simp only [q11EdgeS005G018082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP2 = N3.frac (3487124348160822619157350591219113298872138961) (14638305127948161350334197052565461024674415803601) := by simp only [q11EdgeS005G018082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (14638305127948161350334197052565461024674415803601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56006211141377656354967223633109803326056549657272617921639464939171965849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3487124348160822619157350591219113298872138961 : Int) * (59051878447351889630281 : Int) * (56006211141377656354967223633109803326056549657272617921639464939171965849 : Int) = (205921243138394088211626225673018766235426322663665640800277945478041 : Int) * 14638305127948161350334197052565461024674415803601 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP2 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (205921243138394088211626225673018766235426322663665640800277945478041) (56006211141377656354967223633109803326056549657272617921639464939171965849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56006211141377656354967223633109803326056549657272617921639464939171965849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56006211141377656354967223633109803326056549657272617921639464939171965849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (205921243138394088211626225673018766235426322663665640800277945478041 : Int) * 56006211141377656354967223633109803326056549657272617921639464939171965849 = (205921243138394088211626225673018766235426322663665640800277945478041 : Int) * 56006211141377656354967223633109803326056549657272617921639464939171965849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP2 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 2 q11EdgeS005G018082P08LogP2 q11EdgeS005G018082P08LogP3 q11EdgeS005G018082P08LogP2_exact hBridge19
theorem q11EdgeS005G018082P08LogP4_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P08LogP4 := by
  have hBridge1 : q11EdgeS005G018082P08LogP4 = N3.frac (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521) (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201) := by simp only [q11EdgeS005G018082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP3 = N3.frac (205921243138394088211626225673018766235426322663665640800277945478041) (56006211141377656354967223633109803326056549657272617921639464939171965849) := by simp only [q11EdgeS005G018082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (56006211141377656354967223633109803326056549657272617921639464939171965849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (205921243138394088211626225673018766235426322663665640800277945478041 : Int) * (59051878447351889630281 : Int) * (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 : Int) = (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521 : Int) * 56006211141377656354967223633109803326056549657272617921639464939171965849 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP3 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521) (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521 : Int) * 214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 = (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521 : Int) * 214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP3 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 3 q11EdgeS005G018082P08LogP3 q11EdgeS005G018082P08LogP4 q11EdgeS005G018082P08LogP3_exact hBridge19
theorem q11EdgeS005G018082P08LogP5_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P08LogP5 := by
  have hBridge1 : q11EdgeS005G018082P08LogP5 = N3.frac (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401) (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249) := by simp only [q11EdgeS005G018082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP4 = N3.frac (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521) (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201) := by simp only [q11EdgeS005G018082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12160036219536042045971320894457360204322145035206743618874909753637583194878633123294159521 : Int) * (59051878447351889630281 : Int) * (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 : Int) = (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401 : Int) * 214279977018913436441539649702262121198385013374163483041515242255897170646770845370994782604567201 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP4 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401) (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401 : Int) * 819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 = (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401 : Int) * 819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP4 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 4 q11EdgeS005G018082P08LogP4 q11EdgeS005G018082P08LogP5 q11EdgeS005G018082P08LogP4_exact hBridge19
theorem q11EdgeS005G018082P08LogP6_exact : (q11EdgeS005G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P08LogP6 := by
  have hBridge1 : q11EdgeS005G018082P08LogP6 = N3.frac (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681) (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801) := by simp only [q11EdgeS005G018082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P08LogP5 = N3.frac (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401) (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249) := by simp only [q11EdgeS005G018082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge10 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge9.trans hBridge8
  have hInt11 : (819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (718072980751438752283675734292438269725206203353751321931153826410345126881217726059586893241542365969651326055401 : Int) * (59051878447351889630281 : Int) * (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 : Int) = (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681 : Int) * 819836007747775993647071631823675900460130743281421515217173114599715888633744557170680243810652268863415895307584263222249 * 3826003806577845179749449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P08LogP5 * (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681) (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681 : Int) * 3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 = (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681 : Int) * 3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P08LogP5 * (q11EdgeS005G018082P08LogY ^ 2)) = q11EdgeS005G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08LogY ^ 2) 5 q11EdgeS005G018082P08LogP5 q11EdgeS005G018082P08LogP6 q11EdgeS005G018082P08LogP5_exact hBridge19
def q11EdgeS005G018082P08LogPositive : QI := ⟨((487508913409 : Rat) / 1099511627776), ((487508913419 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P08LogPositive_exact : logPos q11EdgeS005G018082P08LogArgument q11EdgeS005G018082P08LogK = q11EdgeS005G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P08LogArgument q11EdgeS005G018082P08LogK q11EdgeS005G018082P08LogDown q11EdgeS005G018082P08LogUp q11EdgeS005G018082P08LogY q11EdgeS005G018082P08LogH0 q11EdgeS005G018082P08LogP6 q11EdgeS005G018082P08LogPositive
    q11EdgeS005G018082P08LogDown_exact q11EdgeS005G018082P08LogUp_exact q11EdgeS005G018082P08LogY_exact q11EdgeS005G018082P08LogH0_exact q11EdgeS005G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08LogDown = N3.frac (856505705117) (1099511627776) := by simp only [q11EdgeS005G018082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P08LogUp = N3.frac (428252852559) (549755813888) := by simp only [q11EdgeS005G018082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P08LogY = N3.frac (-243005922659) (1956017332893) := by simp only [q11EdgeS005G018082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P08LogH0 = N3.frac (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132) (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985) := by simp only [q11EdgeS005G018082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P08LogP6 = N3.frac (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681) (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801) := by simp only [q11EdgeS005G018082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (856505705117 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1956017332893 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-243005922659 : Int) * 1 < (0 : Int) * 1956017332893 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082P08LogY) = N3.frac (243005922659) (1956017332893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-243005922659) (1956017332893))
  have hInt18 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-243005922659 : Int) * (35252883568132332133591158021781534689192672003746338849206493502239422641121445816264099541824254620278726760131076210101132 : Int) * (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) = (-8566659497864297459532753402167291056076280056091937376644680223525779181629171575053332897578822154025775688095405950214270517360349988 : Int) * 1956017332893 * 35070762553654861950458064250235024630794481795927475928734627680098957458221294945634654874122347056935013299268882371173985 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0) = N3.frac (-8566659497864297459532753402167291056076280056091937376644680223525779181629171575053332897578822154025775688095405950214270517360349988) (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8566659497864297459532753402167291056076280056091937376644680223525779181629171575053332897578822154025775688095405950214270517360349988 : Int) * (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) = (-17133318995728594919065506804334582112152560112183874753289360447051558363258343150106665795157644308051551376190811900428541034720699976 : Int) * 1 * 68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) = N3.frac (-17133318995728594919065506804334582112152560112183874753289360447051558363258343150106665795157644308051551376190811900428541034720699976) (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6135431130633702312794373774161289272758725982751567332393317531843838364561112247447684532903201538894387977465657837393467773781649015872627758406473668617293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (243005922659 : Int) * (42403558375661614355932362535900452853635734108323704970508700314571407502819736166704311238960097176878999157987162441034363440013197681 : Int) * (6135431130633702312794373774161289272758725982751567332393317531843838364561112247447684532903201538894387977465657837393467773781649015872627758406473668617293 : Int) = (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 1956017332893 * 3136695686412574724991212166183472656650715659590320157949991841276023851869234330347159866527802207677503650059501148576904965841311308675222290801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) = N3.frac (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779) (6135431130633702312794373774161289272758725982751567332393317531843838364561112247447684532903201538894387977465657837393467773781649015872627758406473668617293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1956017332893 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-243005922659 : Int) * (-243005922659 : Int) * (3826003806577845179749449 : Int) = (59051878447351889630281 : Int) * 1956017332893 * 1956017332893 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) = N3.frac (59051878447351889630281) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082P08LogY ^ 2) = (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogY) := pow_two q11EdgeS005G018082P08LogY
  have hBridge39 : (q11EdgeS005G018082P08LogY ^ 2) = N3.frac (59051878447351889630281) (3826003806577845179749449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3826003806577845179749449 - (59051878447351889630281 : Int) * 1) * (3826003806577845179749449 : Int) = (3766951928130493290119168 : Int) * 1 * 3826003806577845179749449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2)) = N3.frac (3766951928130493290119168) (3826003806577845179749449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6135431130633702312794373774161289272758725982751567332393317531843838364561112247447684532903201538894387977465657837393467773781649015872627758406473668617293 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3826003806577845179749449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6040734744622433323624794148428491405944307559426281144722254764319382773168310875905772088672255878787421915638216461086473170987909740287368413582848715390976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3766951928130493290119168 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 3826003806577845179749449 * (6040734744622433323624794148428491405944307559426281144722254764319382773168310875905772088672255878787421915638216461086473170987909740287368413582848715390976 : Int) = (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 6135431130633702312794373774161289272758725982751567332393317531843838364561112247447684532903201538894387977465657837393467773781649015872627758406473668617293 * (3766951928130493290119168 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))) = N3.frac (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779) (6040734744622433323624794148428491405944307559426281144722254764319382773168310875905772088672255878787421915638216461086473170987909740287368413582848715390976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6040734744622433323624794148428491405944307559426281144722254764319382773168310875905772088672255878787421915638216461086473170987909740287368413582848715390976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * (3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 : Int) = (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 1 * 6040734744622433323624794148428491405944307559426281144722254764319382773168310875905772088672255878787421915638216461086473170987909740287368413582848715390976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2)))) = N3.frac (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779) (3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G018082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G018082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((428252852559 : Int) * 1099511627776 - (856505705117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (856505705117 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (856505705117 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (856505705117 : Int) = (1 : Int) * 1099511627776 * (856505705117 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) / q11EdgeS005G018082P08LogDown) = N3.frac (1) (856505705117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17133318995728594919065506804334582112152560112183874753289360447051558363258343150106665795157644308051551376190811900428541034720699976 : Int) * 3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 - (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605) * (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) = (-290431750622023030620268484021215920643269369535264572164453448835482332778698497756732054738687323087749611926408530654322662477639491507256867702604628565534771 : Int) * 68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 * 3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) = N3.frac (-290431750622023030620268484021215920643269369535264572164453448835482332778698497756732054738687323087749611926408530654322662477639491507256867702604628565534771) (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-290431750622023030620268484021215920643269369535264572164453448835482332778698497756732054738687323087749611926408530654322662477639491507256867702604628565534771 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) * (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Int) = (49170352344655379705712986244352501449207034469606566197538194539948339450080142984792418633989701946706805027953832699711693134073827264297506930394303535309161597268996009021 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogK : Rat) * L2.lo)) = N3.frac (49170352344655379705712986244352501449207034469606566197538194539948339450080142984792418633989701946706805027953832699711693134073827264297506930394303535309161597268996009021) (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17133318995728594919065506804334582112152560112183874753289360447051558363258343150106665795157644308051551376190811900428541034720699976 : Int) * 3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 + (10304315827102417926132783788234174557073681049685998578199771104529348422362985131344932987856601842151782312387154518260866170065144301608364153779 : Int) * 68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605) * (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) = (-290431750614088707433399622218093677126329055126317837756195229930268509028210899471512556187551724687100028507951658273784553498578624556306706590366188167124941 : Int) * 68599019432723680881577090734388344626740784318092102175380964575200534781739887815336999060073335934475332732863403722532683804966388605 * 3020367372311216661812397074214245702972153779713140572361127382159691386584155437952886044336127939393710957819108230543236585493954870143684206791424357695488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) = N3.frac (-290431750614088707433399622218093677126329055126317837756195229930268509028210899471512556187551724687100028507951658273784553498578624556306706590366188167124941) (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (856505705117 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-290431750614088707433399622218093677126329055126317837756195229930268509028210899471512556187551724687100028507951658273784553498578624556306706590366188167124941 : Int) * 856505705117 + (1 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) * (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) = (-290431750612731049882034015749321823567307895157232980943937767064536737998336832289041618666752886065078304627093168224731216097843032713951017459901257065060301 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 * 856505705117 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) / q11EdgeS005G018082P08LogDown)) = N3.frac (-290431750612731049882034015749321823567307895157232980943937767064536737998336832289041618666752886065078304627093168224731216097843032713951017459901257065060301) (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-290431750612731049882034015749321823567307895157232980943937767064536737998336832289041618666752886065078304627093168224731216097843032713951017459901257065060301 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880) * (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Int) = (49170352345541532043683463320905265911750450230753500307813459373030076386718088113216292273646659274195052749281115766104403352365759891218683490616790424717252991656689259459 : Int) * 1162841438339818414797772873572484595644279205189559120359034042131481183834899843611861127069409256666578718760356668759146085415172625005318419614698377712762880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) / q11EdgeS005G018082P08LogDown)) + ((q11EdgeS005G018082P08LogK : Rat) * L2.hi)) = N3.frac (49170352345541532043683463320905265911750450230753500307813459373030076386718088113216292273646659274195052749281115766104403352365759891218683490616790424717252991656689259459) (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (487508913409 : Int) * 110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 ≤ (49170352344655379705712986244352501449207034469606566197538194539948339450080142984792418633989701946706805027953832699711693134073827264297506930394303535309161597268996009021 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (49170352344655379705712986244352501449207034469606566197538194539948339450080142984792418633989701946706805027953832699711693134073827264297506930394303535309161597268996009021 : Int) * 1099511627776 < ((487508913409 : Int)+1) * 110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogK : Rat) * L2.lo))) = N3.frac (487508913409) 1099511627776 := root129_rdn_cert (487508913409 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((487508913419 : Int)-1) * 110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 < (49170352345541532043683463320905265911750450230753500307813459373030076386718088113216292273646659274195052749281115766104403352365759891218683490616790424717252991656689259459 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (49170352345541532043683463320905265911750450230753500307813459373030076386718088113216292273646659274195052749281115766104403352365759891218683490616790424717252991656689259459 : Int) * 1099511627776 ≤ (487508913419 : Int) * 110897201379758683662202155453918895306041641730266487155822185719631307967653259621797669131222654024751541019473711849131210843579542637378541909665906688000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) / q11EdgeS005G018082P08LogDown)) + ((q11EdgeS005G018082P08LogK : Rat) * L2.hi))) = N3.frac (487508913419) 1099511627776 := root129_rup_cert (487508913419 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082P08LogPositive.lo = N3.frac (487508913409) (1099511627776) := by simp only [q11EdgeS005G018082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082P08LogPositive.hi = N3.frac (487508913419) (1099511627776) := by simp only [q11EdgeS005G018082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (487508913409 : Int) * 1099511627776 = (487508913409 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogK : Rat) * L2.lo))) = q11EdgeS005G018082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (487508913419 : Int) * 1099511627776 = (487508913419 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082P08LogY * q11EdgeS005G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P08LogY) * q11EdgeS005G018082P08LogP6) / ((1 : Rat) - (q11EdgeS005G018082P08LogY ^ 2))))) + ((q11EdgeS005G018082P08LogUp - q11EdgeS005G018082P08LogDown) / q11EdgeS005G018082P08LogDown)) + ((q11EdgeS005G018082P08LogK : Rat) * L2.hi))) = q11EdgeS005G018082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082P08LogValue : QI := ⟨((487508913409 : Rat) / 1099511627776), ((487508913419 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P08LogValue_exact : logI q11EdgeS005G018082P08LogArgument = q11EdgeS005G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P08LogArgument q11EdgeS005G018082P08LogK q11EdgeS005G018082P08LogPositive q11EdgeS005G018082P08LogValue q11EdgeS005G018082P08LogK_exact q11EdgeS005G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08LogArgument = N3.frac (605856974597684539294367717803729138837310881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (605856974597684539294367717803729138837310881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P08LogPositive.lo = N3.frac (487508913409) (1099511627776) := by simp only [q11EdgeS005G018082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P08LogPositive.hi = N3.frac (487508913419) (1099511627776) := by simp only [q11EdgeS005G018082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P08LogValue.lo = N3.frac (487508913409) (1099511627776) := by simp only [q11EdgeS005G018082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P08LogValue.hi = N3.frac (487508913419) (1099511627776) := by simp only [q11EdgeS005G018082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (487508913409 : Int) * 1099511627776 = (487508913409 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P08LogPositive.lo = q11EdgeS005G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (487508913419 : Int) * 1099511627776 = (487508913419 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P08LogPositive.hi = q11EdgeS005G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P08AtanMagnitude : Rat := ((14828812436752680450641 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P08AtanReduced : Rat := ((14828812436752680450641 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P08AtanRatio : Rat := ((377403953160721802564 : Rat) / 123070231702058041351923)
def q11EdgeS005G018082P08AtanDown : Rat := ((3371733595 : Rat) / 1099511627776)
def q11EdgeS005G018082P08AtanUp : Rat := ((842933399 : Rat) / 274877906944)
def q11EdgeS005G018082P08AtanIndex : Nat := 3
theorem q11EdgeS005G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P08AtanArgument = q11EdgeS005G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P08AtanArgument = N3.frac (-14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-14828812436752680450641 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P08AtanArgument) = N3.frac (14828812436752680450641) (19645948597950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-14828812436752680450641) (19645948597950000000000))
  have hBridge8 : q11EdgeS005G018082P08AtanMagnitude = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14828812436752680450641 : Int) * 19645948597950000000000 = (14828812436752680450641 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P08AtanArgument) = q11EdgeS005G018082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P08AtanMagnitude = q11EdgeS005G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P08AtanMagnitude = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (14828812436752680450641 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P08AtanReduced = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14828812436752680450641 : Int) * 19645948597950000000000 = (14828812436752680450641 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P08AtanMagnitude = q11EdgeS005G018082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P08AtanIndex_exact : atIdx q11EdgeS005G018082P08AtanReduced = q11EdgeS005G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P08AtanReduced = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 19645948597950000000000 ≤ (14828812436752680450641 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 19645948597950000000000 ≤ (14828812436752680450641 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 19645948597950000000000 ≤ (14828812436752680450641 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G018082P08AtanIndex]
theorem q11EdgeS005G018082P08AtanRatio_exact : (q11EdgeS005G018082P08AtanReduced - (q11EdgeS005G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P08AtanReduced * ((q11EdgeS005G018082P08AtanIndex : Rat) / 4)) = q11EdgeS005G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P08AtanReduced = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G018082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G018082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((14828812436752680450641 : Int) * 4 - (3 : Int) * 19645948597950000000000) * (19645948597950000000000 : Int) = (94350988290180450641 : Int) * 19645948597950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P08AtanReduced - ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (94350988290180450641) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26194598130600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14828812436752680450641 : Int) * (3 : Int) * (26194598130600000000000 : Int) = (14828812436752680450641 : Int) * 19645948597950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P08AtanReduced * ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (14828812436752680450641) (26194598130600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26194598130600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26194598130600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 26194598130600000000000 + (14828812436752680450641 : Int) * 1) * (26194598130600000000000 : Int) = (41023410567352680450641 : Int) * 1 * 26194598130600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P08AtanReduced * ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (41023410567352680450641) (26194598130600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (26194598130600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (123070231702058041351923 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41023410567352680450641 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (94350988290180450641 : Int) * 26194598130600000000000 * (123070231702058041351923 : Int) = (377403953160721802564 : Int) * 19645948597950000000000 * (41023410567352680450641 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P08AtanReduced - ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P08AtanReduced * ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (377403953160721802564) (123070231702058041351923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P08AtanRatio = N3.frac (377403953160721802564) (123070231702058041351923) := by simp only [q11EdgeS005G018082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (123070231702058041351923 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (123070231702058041351923 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (377403953160721802564 : Int) * 123070231702058041351923 = (377403953160721802564 : Int) * 123070231702058041351923 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P08AtanReduced - ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P08AtanReduced * ((q11EdgeS005G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P08AtanDown_exact : rdn q11EdgeS005G018082P08AtanRatio = q11EdgeS005G018082P08AtanDown := by
  have hBridge1 : q11EdgeS005G018082P08AtanRatio = N3.frac (377403953160721802564) (123070231702058041351923) := by simp only [q11EdgeS005G018082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (123070231702058041351923 : Nat) := by decide +kernel
  have hInt3 : (3371733595 : Int) * 123070231702058041351923 ≤ (377403953160721802564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (377403953160721802564 : Int) * 1099511627776 < ((3371733595 : Int)+1) * 123070231702058041351923 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P08AtanRatio) = N3.frac (3371733595) 1099511627776 := root129_rdn_cert (3371733595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3371733595 : Int) * 1099511627776 = (3371733595 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P08AtanRatio) = q11EdgeS005G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P08AtanUp_exact : rup q11EdgeS005G018082P08AtanRatio = q11EdgeS005G018082P08AtanUp := by
  have hBridge1 : q11EdgeS005G018082P08AtanRatio = N3.frac (377403953160721802564) (123070231702058041351923) := by simp only [q11EdgeS005G018082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (123070231702058041351923 : Nat) := by decide +kernel
  have hInt3 : ((3371733596 : Int)-1) * 123070231702058041351923 < (377403953160721802564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (377403953160721802564 : Int) * 1099511627776 ≤ (3371733596 : Int) * 123070231702058041351923 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P08AtanRatio) = N3.frac (3371733596) 1099511627776 := root129_rup_cert (3371733596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P08AtanUp = N3.frac (842933399) (274877906944) := by simp only [q11EdgeS005G018082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3371733596 : Int) * 274877906944 = (842933399 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P08AtanRatio) = q11EdgeS005G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P08AtanH0 : Rat := ((1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G018082P08AtanH1 : Rat := ((493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G018082P08AtanH2 : Rat := ((1224416791423045192588629614913434445578362723700341998011746144642134974893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G018082P08AtanH3 : Rat := ((144687603832927780119888083000097149846946619557199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082P08AtanH4 : Rat := ((13298081698474000057151711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P08AtanP1 : Rat := ((11368587435651624025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P08AtanP2 : Rat := ((129244780282055968631342865619957200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P08AtanP3 : Rat := ((1469330585238136244886672594818768295513459778273995015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P08AtanP4 : Rat := ((16704213230156923306445188983806934611643685650928495824281511856786500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P08AtanP5 : Rat := ((189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P08AtanP6 : Rat := ((2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P08AtanH6_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 6 0 = q11EdgeS005G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P08AtanH5_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 5 1 = q11EdgeS005G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11368587435651624025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH6)) = q11EdgeS005G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 5 0 q11EdgeS005G018082P08AtanH6 q11EdgeS005G018082P08AtanH5 q11EdgeS005G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_348e4740f803cd63 : q11EdgeS005G018082P08AtanH4 = N3.frac (13298081698474000057151711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanH4_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 4 2 = q11EdgeS005G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH4 = N3.frac (13298081698474000057151711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_348e4740f803cd63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11368587435651624025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11368587435651624025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH5) = N3.frac (-11368587435651624025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11368587435651624025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298081698474000057151711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH5)) = N3.frac (13298081698474000057151711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298081698474000057151711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298081698474000057151711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH5)) = q11EdgeS005G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 4 1 q11EdgeS005G018082P08AtanH5 q11EdgeS005G018082P08AtanH4 q11EdgeS005G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_784bda835fab3a8e : q11EdgeS005G018082P08AtanH3 = N3.frac (144687603832927780119888083000097149846946619557199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanH3_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 3 3 = q11EdgeS005G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH3 = N3.frac (144687603832927780119888083000097149846946619557199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_784bda835fab3a8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH4 = N3.frac (13298081698474000057151711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_348e4740f803cd63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11368587435651624025 : Int) * (13298081698474000057151711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-151180404515540325245062687838442712957456775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH4) = N3.frac (-151180404515540325245062687838442712957456775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-151180404515540325245062687838442712957456775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687603832927780119888083000097149846946619557199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH4)) = N3.frac (144687603832927780119888083000097149846946619557199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687603832927780119888083000097149846946619557199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687603832927780119888083000097149846946619557199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH4)) = q11EdgeS005G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 3 2 q11EdgeS005G018082P08AtanH4 q11EdgeS005G018082P08AtanH3 q11EdgeS005G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_70c3691fc5f063b1 : q11EdgeS005G018082P08AtanH2 = N3.frac (1224416791423045192588629614913434445578362723700341998011746144642134974893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanH2_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 2 4 = q11EdgeS005G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH2 = N3.frac (1224416791423045192588629614913434445578362723700341998011746144642134974893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70c3691fc5f063b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH3 = N3.frac (144687603832927780119888083000097149846946619557199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_784bda835fab3a8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11368587435651624025 : Int) * (144687603832927780119888083000097149846946619557199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1644893675029562519110620281617178016723366892387993305390570730105975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH3) = N3.frac (-1644893675029562519110620281617178016723366892387993305390570730105975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1644893675029562519110620281617178016723366892387993305390570730105975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224416791423045192588629614913434445578362723700341998011746144642134974893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH3)) = N3.frac (1224416791423045192588629614913434445578362723700341998011746144642134974893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224416791423045192588629614913434445578362723700341998011746144642134974893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224416791423045192588629614913434445578362723700341998011746144642134974893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH3)) = q11EdgeS005G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 2 3 q11EdgeS005G018082P08AtanH3 q11EdgeS005G018082P08AtanH2 q11EdgeS005G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14d3eab8a2086bd6 : q11EdgeS005G018082P08AtanH1 = N3.frac (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanH1_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 1 5 = q11EdgeS005G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH1 = N3.frac (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d3eab8a2086bd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH2 = N3.frac (1224416791423045192588629614913434445578362723700341998011746144642134974893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70c3691fc5f063b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11368587435651624025 : Int) * (1224416791423045192588629614913434445578362723700341998011746144642134974893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2783977870194581348760983990025052489920491589706700182945342389801844853438508089277610120865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH2) = N3.frac (-2783977870194581348760983990025052489920491589706700182945342389801844853438508089277610120865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2783977870194581348760983990025052489920491589706700182945342389801844853438508089277610120865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH2)) = N3.frac (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH2)) = q11EdgeS005G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 1 4 q11EdgeS005G018082P08AtanH2 q11EdgeS005G018082P08AtanH1 q11EdgeS005G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5b99a8d25c19e6a : q11EdgeS005G018082P08AtanH0 = N3.frac (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanH0_exact : hsum (-q11EdgeS005G018082P08AtanDown ^ 2) 0 6 = q11EdgeS005G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge8 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (-11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P08AtanH0 = N3.frac (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5b99a8d25c19e6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P08AtanH1 = N3.frac (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d3eab8a2086bd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11368587435651624025 : Int) * (493410221319860034451901253141176513420734824172797083157583666064542954810474528547214964472228191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5609377242719047858021139706407720155066472123468480932975101121818003312831366921628411373794858436345005419537888775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH1) = N3.frac (-5609377242719047858021139706407720155066472123468480932975101121818003312831366921628411373794858436345005419537888775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5609377242719047858021139706407720155066472123468480932975101121818003312831366921628411373794858436345005419537888775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH1)) = N3.frac (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P08AtanDown ^ 2)) * q11EdgeS005G018082P08AtanH1)) = q11EdgeS005G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P08AtanDown ^ 2) 0 5 q11EdgeS005G018082P08AtanH1 q11EdgeS005G018082P08AtanH0 q11EdgeS005G018082P08AtanH1_exact hBridge33
theorem q11EdgeS005G018082P08AtanP0_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_792408d21977a050 : q11EdgeS005G018082P08AtanP1 = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP1_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP1 = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_792408d21977a050
  have hBridge2 : q11EdgeS005G018082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP0 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11368587435651624025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11368587435651624025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP0 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 0 q11EdgeS005G018082P08AtanP0 q11EdgeS005G018082P08AtanP1 q11EdgeS005G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf867ef4eb7d2463 : q11EdgeS005G018082P08AtanP2 = N3.frac (129244780282055968631342865619957200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP2_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP2 = N3.frac (129244780282055968631342865619957200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf867ef4eb7d2463
  have hBridge2 : q11EdgeS005G018082P08AtanP1 = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_792408d21977a050
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11368587435651624025 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (129244780282055968631342865619957200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP1 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (129244780282055968631342865619957200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129244780282055968631342865619957200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (129244780282055968631342865619957200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP1 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 1 q11EdgeS005G018082P08AtanP1 q11EdgeS005G018082P08AtanP2 q11EdgeS005G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc2f09adb20eec11 : q11EdgeS005G018082P08AtanP3 = N3.frac (1469330585238136244886672594818768295513459778273995015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP3_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP3 = N3.frac (1469330585238136244886672594818768295513459778273995015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc2f09adb20eec11
  have hBridge2 : q11EdgeS005G018082P08AtanP2 = N3.frac (129244780282055968631342865619957200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf867ef4eb7d2463
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129244780282055968631342865619957200625 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1469330585238136244886672594818768295513459778273995015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP2 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (1469330585238136244886672594818768295513459778273995015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1469330585238136244886672594818768295513459778273995015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1469330585238136244886672594818768295513459778273995015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP2 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 2 q11EdgeS005G018082P08AtanP2 q11EdgeS005G018082P08AtanP3 q11EdgeS005G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_309c3c3a51a2aa03 : q11EdgeS005G018082P08AtanP4 = N3.frac (16704213230156923306445188983806934611643685650928495824281511856786500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP4_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP4 = N3.frac (16704213230156923306445188983806934611643685650928495824281511856786500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_309c3c3a51a2aa03
  have hBridge2 : q11EdgeS005G018082P08AtanP3 = N3.frac (1469330585238136244886672594818768295513459778273995015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc2f09adb20eec11
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1469330585238136244886672594818768295513459778273995015625 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16704213230156923306445188983806934611643685650928495824281511856786500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP3 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (16704213230156923306445188983806934611643685650928495824281511856786500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16704213230156923306445188983806934611643685650928495824281511856786500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16704213230156923306445188983806934611643685650928495824281511856786500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP3 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 3 q11EdgeS005G018082P08AtanP3 q11EdgeS005G018082P08AtanP4 q11EdgeS005G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb05efa4403f7724 : q11EdgeS005G018082P08AtanP5 = N3.frac (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP5_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP5 = N3.frac (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb05efa4403f7724
  have hBridge2 : q11EdgeS005G018082P08AtanP4 = N3.frac (16704213230156923306445188983806934611643685650928495824281511856786500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_309c3c3a51a2aa03
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16704213230156923306445188983806934611643685650928495824281511856786500390625 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP4 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP4 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 4 q11EdgeS005G018082P08AtanP4 q11EdgeS005G018082P08AtanP5 q11EdgeS005G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ee05b01f09cfc09 : q11EdgeS005G018082P08AtanP6 = N3.frac (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanP6_exact : (q11EdgeS005G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P08AtanP6 = N3.frac (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ee05b01f09cfc09
  have hBridge2 : q11EdgeS005G018082P08AtanP5 = N3.frac (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb05efa4403f7724
  have hBridge3 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3371733595 : Int) * (3371733595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11368587435651624025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P08AtanDown ^ 2) = (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanDown) := pow_two q11EdgeS005G018082P08AtanDown
  have hBridge10 : (q11EdgeS005G018082P08AtanDown ^ 2) = N3.frac (11368587435651624025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189903308650807628039404535744070057779312943942786564021069535034080539307686409747078134765625 : Int) * (11368587435651624025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P08AtanP5 * (q11EdgeS005G018082P08AtanDown ^ 2)) = N3.frac (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P08AtanP5 * (q11EdgeS005G018082P08AtanDown ^ 2)) = q11EdgeS005G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P08AtanDown ^ 2) 5 q11EdgeS005G018082P08AtanP5 q11EdgeS005G018082P08AtanP6 q11EdgeS005G018082P08AtanP5_exact hBridge19
def q11EdgeS005G018082P08AtanSeries : QI := ⟨((94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105 : Rat) / (9009 * 2 ^ 520)), ((94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G018082P08AtanShifted : QI := ⟨((9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P08AtanPositive : QI := ⟨((9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P08AtanValue : QI := ⟨((-88863584329 : Rat) / 137438953472), ((-355454337315 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6a93251dfa35dcfc : q11EdgeS005G018082P08AtanSeries.lo = N3.frac (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bca99319696b1e02 : q11EdgeS005G018082P08AtanSeries.hi = N3.frac (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanSeries_exact : atser q11EdgeS005G018082P08AtanRatio = q11EdgeS005G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P08AtanRatio q11EdgeS005G018082P08AtanDown q11EdgeS005G018082P08AtanUp q11EdgeS005G018082P08AtanH0 q11EdgeS005G018082P08AtanP6 q11EdgeS005G018082P08AtanSeries
    q11EdgeS005G018082P08AtanDown_exact q11EdgeS005G018082P08AtanUp_exact q11EdgeS005G018082P08AtanH0_exact q11EdgeS005G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08AtanDown = N3.frac (3371733595) (1099511627776) := by simp only [q11EdgeS005G018082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P08AtanUp = N3.frac (842933399) (274877906944) := by simp only [q11EdgeS005G018082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P08AtanH0 = N3.frac (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5b99a8d25c19e6a
  have hBridge7 : q11EdgeS005G018082P08AtanP6 = N3.frac (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ee05b01f09cfc09
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3371733595 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3371733595 : Int) * (1789493556136984933583693965058380821190331047958528425910713958981546984054358116511422601411761722326644553171694475020793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (6033695541263090522572984686186098751111127083573326460405622725933533951207008567602487786422331427303809003552766064503496081640835 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) = N3.frac (6033695541263090522572984686186098751111127083573326460405622725933533951207008567602487786422331427303809003552766064503496081640835) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3371733595 : Int) * (2158932368716243961074784676025782876814428438372961152883352141813069831175173389968739342616911331087343994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) = N3.frac (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat)) = N3.frac (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((6033695541263090522572984686186098751111127083573326460405622725933533951207008567602487786422331427303809003552766064503496081640835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) - ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat))) = N3.frac (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((6033695541263090522572984686186098751111127083573326460405622725933533951207008567602487786422331427303809003552766064503496081640835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7279344796933486785771723799547323211930954946385500258806729532766331759854310448907634441299655150163365624365428466796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (94825774257845999100558159439893340922567173562718321806950787707082675919126196487076530696633699616002935575829161513752892317151852710016460027625638094855 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) + ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat))) = N3.frac (94825774257845999100558159439893340922567173562718321806950787707082675919126196487076530696633699616002935575829161513752892317151852710016460027625638094855) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((842933399 : Int) * 1099511627776 - (3371733595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082P08AtanUp - q11EdgeS005G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((94825774257845999100558159439893340922567173562718321806950787707082675919126196487076530696633699616002935575829161513752892317151852710016460027625638094855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) + ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P08AtanUp - q11EdgeS005G018082P08AtanDown)) = N3.frac (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082P08AtanSeries.lo = N3.frac (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a93251dfa35dcfc
  have hBridge52 : q11EdgeS005G018082P08AtanSeries.hi = N3.frac (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bca99319696b1e02
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) - ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat))) = q11EdgeS005G018082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanH0) + ((q11EdgeS005G018082P08AtanDown * q11EdgeS005G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P08AtanUp - q11EdgeS005G018082P08AtanDown)) = q11EdgeS005G018082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d22faf1ca3313b42 : q11EdgeS005G018082P08AtanShifted.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_433c97ae9120cd3c : q11EdgeS005G018082P08AtanShifted.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanShifted_exact : atanS q11EdgeS005G018082P08AtanReduced = q11EdgeS005G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P08AtanReduced q11EdgeS005G018082P08AtanRatio q11EdgeS005G018082P08AtanIndex q11EdgeS005G018082P08AtanSeries q11EdgeS005G018082P08AtanShifted
    q11EdgeS005G018082P08AtanIndex_exact q11EdgeS005G018082P08AtanRatio_exact q11EdgeS005G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P08AtanSeries.lo = N3.frac (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a93251dfa35dcfc
  have hBridge9 : q11EdgeS005G018082P08AtanSeries.hi = N3.frac (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bca99319696b1e02
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (94825774257845999100558159439883251750678623750033242197764615117110939615570506183717824569501285480183777501546975532417250995113726285261089543770657626105 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G018082P08AtanSeries.lo) = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (94825774285969831790354933452410150365773808811207442474219512805172820968391170482103799168297537298501934744008042336225644582816943522911168189950006290439 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G018082P08AtanSeries.hi) = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P08AtanShifted.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d22faf1ca3313b42
  have hBridge21 : q11EdgeS005G018082P08AtanShifted.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_433c97ae9120cd3c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G018082P08AtanSeries.lo) = q11EdgeS005G018082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G018082P08AtanSeries.hi) = q11EdgeS005G018082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cb5d31cd0e837195 : q11EdgeS005G018082P08AtanPositive.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_432765de7015af58 : q11EdgeS005G018082P08AtanPositive.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P08AtanPositive_exact : atanP q11EdgeS005G018082P08AtanMagnitude = q11EdgeS005G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P08AtanMagnitude q11EdgeS005G018082P08AtanReduced q11EdgeS005G018082P08AtanShifted q11EdgeS005G018082P08AtanPositive
    q11EdgeS005G018082P08AtanReduced_exact q11EdgeS005G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08AtanMagnitude = N3.frac (14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (14828812436752680450641 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P08AtanShifted.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d22faf1ca3313b42
  have hBridge10 : q11EdgeS005G018082P08AtanShifted.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_433c97ae9120cd3c
  have hBridge11 : q11EdgeS005G018082P08AtanPositive.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5d31cd0e837195
  have hBridge12 : q11EdgeS005G018082P08AtanPositive.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_432765de7015af58
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P08AtanShifted.lo = q11EdgeS005G018082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P08AtanShifted.hi = q11EdgeS005G018082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P08AtanValue_exact : atanI q11EdgeS005G018082P08AtanArgument = q11EdgeS005G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P08AtanArgument q11EdgeS005G018082P08AtanMagnitude q11EdgeS005G018082P08AtanPositive q11EdgeS005G018082P08AtanValue
    q11EdgeS005G018082P08AtanMagnitude_exact q11EdgeS005G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08AtanArgument = N3.frac (-14828812436752680450641) (19645948597950000000000) := by simp only [q11EdgeS005G018082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-14828812436752680450641 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P08AtanPositive.lo = N3.frac (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5d31cd0e837195
  have hBridge10 : q11EdgeS005G018082P08AtanPositive.hi = N3.frac (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_432765de7015af58
  have hBridge11 : (-q11EdgeS005G018082P08AtanPositive.hi) = N3.frac (-9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-710908674632 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1414583995166223784645566393872075132104902434178787738357490449942706829113051577430516706694257751135300952475056299972926978612986693925033734872035891342454905480281063424 rfl
  have hInt14 : (-9533632575546666191968139094756607437191206529454177025263051794705226044755322857165486721377339376351494742397839544761579438263480256982339636707868398538356724614147920051 : Int) * 1099511627776 < ((-710908674632 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13330403998101947268828846595487845249054961662222197605869995517646327856791804955041173424187777524750868116177538039888092153497954059083684617654308300657545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P08AtanPositive.hi)) = N3.frac (-710908674632) 1099511627776 := root129_rdn_cert (-710908674632 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P08AtanPositive.lo) = N3.frac (-9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-710908674630 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1414584011378509534666718510719235702595141678942628328721378912103195368344398801120289538616307516028540769083012010980608103261123681721972993231346976648220609948644540415 rfl
  have hInt19 : (-9533632575533255703495811263930522713682261466239571533613593353448913960285795600700391557141074673790543401177069381775442227025398256839918727474239137384950705541406732109 : Int) * 1099511627776 ≤ (-710908674630 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13330403981889661518807694478640684678564722417458357015506107055485839317560457731351400592265727759857628299569582328880411028849817071286745359294997215351779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P08AtanPositive.lo)) = N3.frac (-710908674630) 1099511627776 := root129_rup_cert (-710908674630 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P08AtanValue.lo = N3.frac (-88863584329) (137438953472) := by simp only [q11EdgeS005G018082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P08AtanValue.hi = N3.frac (-355454337315) (549755813888) := by simp only [q11EdgeS005G018082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-710908674632 : Int) * 137438953472 = (-88863584329 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P08AtanPositive.hi)) = q11EdgeS005G018082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-710908674630 : Int) * 549755813888 = (-355454337315 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P08AtanPositive.lo)) = q11EdgeS005G018082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P08 : EV := ⟨⟨((-8092157589 : Rat) / 137438953472), ((-32368630353 : Rat) / 549755813888)⟩, ⟨((487508913409 : Rat) / 2199023255552), ((487508913419 : Rat) / 2199023255552)⟩, ⟨((-88863584329 : Rat) / 137438953472), ((-355454337315 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082P08AtU_exact : edge q11EdgeS005G018082P08U q11EdgeS005G018082Y = q11EdgeS005G018082P08 := by
  refine q11Edge082_exact q11EdgeS005G018082P08U q11EdgeS005G018082Y q11EdgeS005G018082P08LogArgument q11EdgeS005G018082P08AtanArgument q11EdgeS005G018082P08LogValue q11EdgeS005G018082P08AtanValue q11EdgeS005G018082P08
    q11EdgeS005G018082P08LogArgument_exact q11EdgeS005G018082P08AtanArgument_exact q11EdgeS005G018082P08LogValue_exact q11EdgeS005G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P08U = N3.frac (-14828812436752680450641) (19719906039674818205000) := by simp only [q11EdgeS005G018082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-14828812436752680450641 : Int) * 1 < (0 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P08LogValue.lo = N3.frac (487508913409) (1099511627776) := by simp only [q11EdgeS005G018082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P08LogValue.hi = N3.frac (487508913419) (1099511627776) := by simp only [q11EdgeS005G018082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (487508913409 : Int) * (2199023255552 : Int) = (487508913409 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) = N3.frac (487508913409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (487508913419 : Int) * (2199023255552 : Int) = (487508913419 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) = N3.frac (487508913419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P08AtanValue.lo = N3.frac (-88863584329) (137438953472) := by simp only [q11EdgeS005G018082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P08AtanValue.hi = N3.frac (-355454337315) (549755813888) := by simp only [q11EdgeS005G018082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((487508913419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1711514342133 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1711514342133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-14828812436752680450641 : Int) * (-1711514342133 : Int) * (43364531978545266004592856924160000 : Int) = (25379725162302412552303201093157253 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (25379725162302412552303201093157253) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-88863584329 : Int) * (4234817576029811133261021184 : Int) = (-2727827203058014283633671875 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.lo) = N3.frac (-2727827203058014283633671875) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((25379725162302412552303201093157253 : Int) * 4234817576029811133261021184 + (-2727827203058014283633671875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (-2553225397011653712105598906842747 : Int) * 43364531978545266004592856924160000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.lo)) = N3.frac (-2553225397011653712105598906842747) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((487508913409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1711514342143 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1711514342143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-14828812436752680450641 : Int) * (-1711514342143 : Int) * (43364531978545266004592856924160000 : Int) = (25379725162450700676670727897663663 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (25379725162450700676670727897663663) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-355454337315 : Int) * (16939270304119244533044084736 : Int) = (-10911308812201360339850390625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.hi) = N3.frac (-10911308812201360339850390625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((25379725162450700676670727897663663 : Int) * 16939270304119244533044084736 + (-10911308812201360339850390625 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (-2553225396784781793346272102336337 : Int) * 43364531978545266004592856924160000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.hi)) = N3.frac (-2553225396784781793346272102336337) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt79 : (-64737260712 : Int) * 43364531978545266004592856924160000 ≤ (-2553225397011653712105598906842747 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2553225397011653712105598906842747 : Int) * 1099511627776 < ((-64737260712 : Int)+1) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.lo))) = N3.frac (-64737260712) 1099511627776 := root129_rdn_cert (-64737260712 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((-64737260706 : Int)-1) * 43364531978545266004592856924160000 < (-2553225396784781793346272102336337 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2553225396784781793346272102336337 : Int) * 1099511627776 ≤ (-64737260706 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.hi))) = N3.frac (-64737260706) 1099511627776 := root129_rup_cert (-64737260706 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P08.g.lo = N3.frac (-8092157589) (137438953472) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-64737260712 : Int) * 137438953472 = (-8092157589 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.lo))) = q11EdgeS005G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P08.g.hi = N3.frac (-32368630353) (549755813888) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-64737260706 : Int) * 549755813888 = (-32368630353 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P08AtanValue.hi))) = q11EdgeS005G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P08.l.lo = N3.frac (487508913409) (2199023255552) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (487508913409 : Int) * 2199023255552 = (487508913409 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.lo) = q11EdgeS005G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P08.l.hi = N3.frac (487508913419) (2199023255552) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (487508913419 : Int) * 2199023255552 = (487508913419 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P08LogValue.hi) = q11EdgeS005G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P08.a.lo = N3.frac (-88863584329) (137438953472) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-88863584329 : Int) * 137438953472 = (-88863584329 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P08AtanValue.lo = q11EdgeS005G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P08.a.hi = N3.frac (-355454337315) (549755813888) := by simp only [q11EdgeS005G018082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-355454337315 : Int) * 549755813888 = (-355454337315 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P08AtanValue.hi = q11EdgeS005G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P08_exact : edge (q11EdgeS005G018082X - pinnedEdge 8) q11EdgeS005G018082Y = q11EdgeS005G018082P08 := by
  rw [q11EdgeS005G018082P08U_exact]
  exact q11EdgeS005G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
