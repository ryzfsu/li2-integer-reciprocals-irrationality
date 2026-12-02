/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G002.Coordinates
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

def q11EdgeS005G002082P06U : Rat := ((231425255642128716729 : Rat) / 493403098902687605000)
def q11EdgeS005G002082P06LogArgument : Rat := ((350018255497644651117398720638032324459441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082P06AtanArgument : Rat := ((77141751880709572243 : Rat) / 181493987212500000000)
theorem q11EdgeS005G002082P06U_exact : q11EdgeS005G002082X - pinnedEdge 6 = q11EdgeS005G002082P06U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (32 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (231425255642128716729 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 6) = N3.frac (231425255642128716729) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P06U = N3.frac (231425255642128716729) (493403098902687605000) := by simp only [q11EdgeS005G002082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (231425255642128716729 : Int) * 493403098902687605000 = (231425255642128716729 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 6) = q11EdgeS005G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P06LogArgument_exact : q11EdgeS005G002082P06U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P06LogArgument := by
  have hBridge1 : q11EdgeS005G002082P06U = N3.frac (231425255642128716729) (493403098902687605000) := by simp only [q11EdgeS005G002082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231425255642128716729 : Int) * (231425255642128716729 : Int) * (243446618006775326481245492220636025000000 : Int) = (53557648949024629435992470638032324459441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06U * q11EdgeS005G002082P06U) = N3.frac (53557648949024629435992470638032324459441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06U ^ 2) = (q11EdgeS005G002082P06U * q11EdgeS005G002082P06U) := pow_two q11EdgeS005G002082P06U
  have hBridge8 : (q11EdgeS005G002082P06U ^ 2) = N3.frac (53557648949024629435992470638032324459441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((53557648949024629435992470638032324459441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P06U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P06LogArgument = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 = (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P06U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P06AtanArgument_exact : q11EdgeS005G002082P06U / q11EdgeS005G002082Y = q11EdgeS005G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P06U = N3.frac (231425255642128716729) (493403098902687605000) := by simp only [q11EdgeS005G002082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231425255642128716729 : Int) * 98680619780537521 * (181493987212500000000 : Int) = (77141751880709572243 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06U / q11EdgeS005G002082Y) = N3.frac (77141751880709572243) (181493987212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P06AtanArgument = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77141751880709572243 : Int) * 181493987212500000000 = (77141751880709572243 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P06U / q11EdgeS005G002082Y) = q11EdgeS005G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P06LogK : Int := 1
def q11EdgeS005G002082P06LogDown : Rat := ((790417926123 : Rat) / 1099511627776)
def q11EdgeS005G002082P06LogUp : Rat := ((197604481531 : Rat) / 274877906944)
def q11EdgeS005G002082P06LogY : Rat := ((-309093701653 : Rat) / 1889929553899)
theorem q11EdgeS005G002082P06LogK_exact : logRed q11EdgeS005G002082P06LogArgument = q11EdgeS005G002082P06LogK := by
  have hBridge1 : q11EdgeS005G002082P06LogArgument = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-34575235007078818271799913360572838169839 : Int) * 350018255497644651117398720638032324459441 + (49710953225326849451495841984978013728217 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P06LogArgument.num = (350018255497644651117398720638032324459441 : Int) ∧ q11EdgeS005G002082P06LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (-34575235007078818271799913360572838169839) (49710953225326849451495841984978013728217) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 350018255497644651117398720638032324459441 := by decide +kernel
  have hInt6 : (350018255497644651117398720638032324459441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 350018255497644651117398720638032324459441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (350018255497644651117398720638032324459441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P06LogArgument / pow2z (1 : Int)) = N3.frac (350018255497644651117398720638032324459441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (350018255497644651117398720638032324459441 : Int) * 3 ≤ (4 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 486893236013550652962490984441272050000000 ≤ (350018255497644651117398720638032324459441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 350018255497644651117398720638032324459441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P06LogDown_exact : rdn (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK) = q11EdgeS005G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogArgument = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (350018255497644651117398720638032324459441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK) = N3.frac (350018255497644651117398720638032324459441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : (790417926123 : Int) * 486893236013550652962490984441272050000000 ≤ (350018255497644651117398720638032324459441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (350018255497644651117398720638032324459441 : Int) * 1099511627776 < ((790417926123 : Int)+1) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK)) = N3.frac (790417926123) 1099511627776 := root129_rdn_cert (790417926123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P06LogDown = N3.frac (790417926123) (1099511627776) := by simp only [q11EdgeS005G002082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790417926123 : Int) * 1099511627776 = (790417926123 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK)) = q11EdgeS005G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P06LogUp_exact : rup (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK) = q11EdgeS005G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogArgument = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (350018255497644651117398720638032324459441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (350018255497644651117398720638032324459441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK) = N3.frac (350018255497644651117398720638032324459441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : ((790417926124 : Int)-1) * 486893236013550652962490984441272050000000 < (350018255497644651117398720638032324459441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (350018255497644651117398720638032324459441 : Int) * 1099511627776 ≤ (790417926124 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK)) = N3.frac (790417926124) 1099511627776 := root129_rup_cert (790417926124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P06LogUp = N3.frac (197604481531) (274877906944) := by simp only [q11EdgeS005G002082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (790417926124 : Int) * 274877906944 = (197604481531 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P06LogArgument / pow2z q11EdgeS005G002082P06LogK)) = q11EdgeS005G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P06LogY_exact : logCoordinate q11EdgeS005G002082P06LogDown = q11EdgeS005G002082P06LogY := by
  have hBridge1 : q11EdgeS005G002082P06LogDown = N3.frac (790417926123) (1099511627776) := by simp only [q11EdgeS005G002082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((790417926123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309093701653 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P06LogDown - (1 : Rat)) = N3.frac (-309093701653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((790417926123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889929553899 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P06LogDown + (1 : Rat)) = N3.frac (1889929553899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-309093701653 : Int) * 1099511627776 * (1889929553899 : Int) = (-309093701653 : Int) * 1099511627776 * (1889929553899 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P06LogDown - (1 : Rat)) / (q11EdgeS005G002082P06LogDown + (1 : Rat))) = N3.frac (-309093701653) (1889929553899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P06LogDown = ((q11EdgeS005G002082P06LogDown - (1 : Rat)) / (q11EdgeS005G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P06LogDown = N3.frac (-309093701653) (1889929553899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-309093701653 : Int) * 1889929553899 = (-309093701653 : Int) * 1889929553899 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P06LogDown = q11EdgeS005G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P06LogH0 : Rat := ((184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788 : Rat) / 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315)
def q11EdgeS005G002082P06LogH1 : Rat := ((17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297 : Rat) / 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315)
def q11EdgeS005G002082P06LogH2 : Rat := ((2926890657206294952191655151561171393544253026849339290381455783865940057888 : Rat) / 14354373821512149158944586640906667464990883148998292483727893315595560379315)
def q11EdgeS005G002082P06LogH3 : Rat := ((117262985626565299760732587069796648958733452982045 : Rat) / 803753755185056016289308367048891490894345633797263)
def q11EdgeS005G002082P06LogH4 : Rat := ((3650001923029417143774172 : Rat) / 32146503468307858314919809)
def q11EdgeS005G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P06LogP1 : Rat := ((95538916401553774932409 : Rat) / 3571833718700873146102201)
def q11EdgeS005G002082P06LogP2 : Rat := ((9127684547183080906746092419755782592518543281 : Rat) / 12757996114048508195068386778553833188799137044401)
def q11EdgeS005G002082P06LogP3 : Rat := ((872049090893078589684401185024949209704835280327218106775514916093929 : Rat) / 45569440703213171933157417907640214174574232219042198361040931160620826601)
def q11EdgeS005G002082P06LogP4 : Rat := ((83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961 : Rat) / 162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801)
def q11EdgeS005G002082P06LogP5 : Rat := ((7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049 : Rat) / 581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001)
def q11EdgeS005G002082P06LogP6 : Rat := ((760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041 : Rat) / 2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201)
theorem q11EdgeS005G002082P06LogH6_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 6 0 = q11EdgeS005G002082P06LogH6 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P06LogH5_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 5 1 = q11EdgeS005G002082P06LogH5 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3571833718700873146102201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH6)) = q11EdgeS005G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 5 0 q11EdgeS005G002082P06LogH6 q11EdgeS005G002082P06LogH5 q11EdgeS005G002082P06LogH6_exact hBridge32
theorem q11EdgeS005G002082P06LogH4_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 4 2 = q11EdgeS005G002082P06LogH4 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH4 = N3.frac (3650001923029417143774172) (32146503468307858314919809) := by simp only [q11EdgeS005G002082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (1 : Int) * (3571833718700873146102201 : Int) = (8685356036504888630219 : Int) * 3571833718700873146102201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH5) = N3.frac (8685356036504888630219) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32146503468307858314919809 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3571833718700873146102201 + (8685356036504888630219 : Int) * 9) * (32146503468307858314919809 : Int) = (3650001923029417143774172 : Int) * 9 * 3571833718700873146102201 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH5)) = N3.frac (3650001923029417143774172) (32146503468307858314919809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32146503468307858314919809 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32146503468307858314919809 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3650001923029417143774172 : Int) * 32146503468307858314919809 = (3650001923029417143774172 : Int) * 32146503468307858314919809 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH5)) = q11EdgeS005G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 4 1 q11EdgeS005G002082P06LogH5 q11EdgeS005G002082P06LogH4 q11EdgeS005G002082P06LogH5_exact hBridge32
theorem q11EdgeS005G002082P06LogH3_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 3 3 = q11EdgeS005G002082P06LogH3 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH3 = N3.frac (117262985626565299760732587069796648958733452982045) (803753755185056016289308367048891490894345633797263) := by simp only [q11EdgeS005G002082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH4 = N3.frac (3650001923029417143774172) (32146503468307858314919809) := by simp only [q11EdgeS005G002082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32146503468307858314919809 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (114821965026436573755615481006984498699192233399609 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (3650001923029417143774172 : Int) * (114821965026436573755615481006984498699192233399609 : Int) = (348717228589818000731015151830307179934459940348 : Int) * 3571833718700873146102201 * 32146503468307858314919809 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH4) = N3.frac (348717228589818000731015151830307179934459940348) (114821965026436573755615481006984498699192233399609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114821965026436573755615481006984498699192233399609 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (803753755185056016289308367048891490894345633797263 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 114821965026436573755615481006984498699192233399609 + (348717228589818000731015151830307179934459940348 : Int) * 7) * (803753755185056016289308367048891490894345633797263 : Int) = (117262985626565299760732587069796648958733452982045 : Int) * 7 * 114821965026436573755615481006984498699192233399609 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH4)) = N3.frac (117262985626565299760732587069796648958733452982045) (803753755185056016289308367048891490894345633797263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (803753755185056016289308367048891490894345633797263 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (803753755185056016289308367048891490894345633797263 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (117262985626565299760732587069796648958733452982045 : Int) * 803753755185056016289308367048891490894345633797263 = (117262985626565299760732587069796648958733452982045 : Int) * 803753755185056016289308367048891490894345633797263 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH4)) = q11EdgeS005G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 3 2 q11EdgeS005G002082P06LogH4 q11EdgeS005G002082P06LogH3 q11EdgeS005G002082P06LogH4_exact hBridge32
theorem q11EdgeS005G002082P06LogH2_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 2 4 = q11EdgeS005G002082P06LogH2 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH2 = N3.frac (2926890657206294952191655151561171393544253026849339290381455783865940057888) (14354373821512149158944586640906667464990883148998292483727893315595560379315) := by simp only [q11EdgeS005G002082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH3 = N3.frac (117262985626565299760732587069796648958733452982045) (803753755185056016289308367048891490894345633797263) := by simp only [q11EdgeS005G002082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (803753755185056016289308367048891490894345633797263 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2870874764302429831788917328181333492998176629799658496745578663119112075863 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (117262985626565299760732587069796648958733452982045 : Int) * (2870874764302429831788917328181333492998176629799658496745578663119112075863 : Int) = (11203178580773024080547564675967580109215279409936158727175424149365596405 : Int) * 3571833718700873146102201 * 803753755185056016289308367048891490894345633797263 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH3) = N3.frac (11203178580773024080547564675967580109215279409936158727175424149365596405) (2870874764302429831788917328181333492998176629799658496745578663119112075863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2870874764302429831788917328181333492998176629799658496745578663119112075863 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14354373821512149158944586640906667464990883148998292483727893315595560379315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2870874764302429831788917328181333492998176629799658496745578663119112075863 + (11203178580773024080547564675967580109215279409936158727175424149365596405 : Int) * 5) * (14354373821512149158944586640906667464990883148998292483727893315595560379315 : Int) = (2926890657206294952191655151561171393544253026849339290381455783865940057888 : Int) * 5 * 2870874764302429831788917328181333492998176629799658496745578663119112075863 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH3)) = N3.frac (2926890657206294952191655151561171393544253026849339290381455783865940057888) (14354373821512149158944586640906667464990883148998292483727893315595560379315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14354373821512149158944586640906667464990883148998292483727893315595560379315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14354373821512149158944586640906667464990883148998292483727893315595560379315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2926890657206294952191655151561171393544253026849339290381455783865940057888 : Int) * 14354373821512149158944586640906667464990883148998292483727893315595560379315 = (2926890657206294952191655151561171393544253026849339290381455783865940057888 : Int) * 14354373821512149158944586640906667464990883148998292483727893315595560379315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH3)) = q11EdgeS005G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 2 3 q11EdgeS005G002082P06LogH3 q11EdgeS005G002082P06LogH2 q11EdgeS005G002082P06LogH3_exact hBridge32
theorem q11EdgeS005G002082P06LogH1_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 1 5 = q11EdgeS005G002082P06LogH1 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH1 = N3.frac (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297) (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315) := by simp only [q11EdgeS005G002082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH2 = N3.frac (2926890657206294952191655151561171393544253026849339290381455783865940057888) (14354373821512149158944586640906667464990883148998292483727893315595560379315) := by simp only [q11EdgeS005G002082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14354373821512149158944586640906667464990883148998292483727893315595560379315 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (2926890657206294952191655151561171393544253026849339290381455783865940057888 : Int) * (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) = (279631961815321000324249782830742990123426685365439067944732454063203270482376115689362172747292192 : Int) * 3571833718700873146102201 * 14354373821512149158944586640906667464990883148998292483727893315595560379315 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH2) = N3.frac (279631961815321000324249782830742990123426685365439067944732454063203270482376115689362172747292192) (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 + (279631961815321000324249782830742990123426685365439067944732454063203270482376115689362172747292192 : Int) * 3) * (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) = (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297 : Int) * 3 * 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH2)) = N3.frac (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297) (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297 : Int) * 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 = (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297 : Int) * 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH2)) = q11EdgeS005G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 1 4 q11EdgeS005G002082P06LogH2 q11EdgeS005G002082P06LogH1 q11EdgeS005G002082P06LogH2_exact hBridge32
theorem q11EdgeS005G002082P06LogH0_exact : hsum (q11EdgeS005G002082P06LogY ^ 2) 0 6 = q11EdgeS005G002082P06LogH0 := by
  have hBridge1 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge8 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P06LogH0 = N3.frac (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788) (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315) := by simp only [q11EdgeS005G002082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P06LogH1 = N3.frac (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297) (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315) := by simp only [q11EdgeS005G002082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95538916401553774932409 : Int) * (17370110770653388751382219674412710515904475022712581225728602098116648170524206927222908586519416297 : Int) * (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) = (1659521560803182923983615081928096878356333508849445358151010314574671428108704400393604230736764784946976162585437308069473 : Int) * 3571833718700873146102201 * 51271436426514203253173909674745902577343145012041426473351608932160334700125492434600639241316372315 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH1) = N3.frac (1659521560803182923983615081928096878356333508849445358151010314574671428108704400393604230736764784946976162585437308069473) (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 + (1659521560803182923983615081928096878356333508849445358151010314574671428108704400393604230736764784946976162585437308069473 : Int) * 1) * (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) = (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788 : Int) * 1 * 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH1)) = N3.frac (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788) (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788 : Int) * 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 = (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788 : Int) * 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P06LogY ^ 2) * q11EdgeS005G002082P06LogH1)) = q11EdgeS005G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 0 5 q11EdgeS005G002082P06LogH1 q11EdgeS005G002082P06LogH0 q11EdgeS005G002082P06LogH1_exact hBridge32
theorem q11EdgeS005G002082P06LogP0_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P06LogP0 := by
  have hBridge1 : q11EdgeS005G002082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P06LogP1_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P06LogP1 := by
  have hBridge1 : q11EdgeS005G002082P06LogP1 = N3.frac (95538916401553774932409) (3571833718700873146102201) := by simp only [q11EdgeS005G002082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (95538916401553774932409 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP0 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95538916401553774932409 : Int) * 3571833718700873146102201 = (95538916401553774932409 : Int) * 3571833718700873146102201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP0 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 0 q11EdgeS005G002082P06LogP0 q11EdgeS005G002082P06LogP1 q11EdgeS005G002082P06LogP0_exact hBridge19
theorem q11EdgeS005G002082P06LogP2_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P06LogP2 := by
  have hBridge1 : q11EdgeS005G002082P06LogP2 = N3.frac (9127684547183080906746092419755782592518543281) (12757996114048508195068386778553833188799137044401) := by simp only [q11EdgeS005G002082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP1 = N3.frac (95538916401553774932409) (3571833718700873146102201) := by simp only [q11EdgeS005G002082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12757996114048508195068386778553833188799137044401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95538916401553774932409 : Int) * (95538916401553774932409 : Int) * (12757996114048508195068386778553833188799137044401 : Int) = (9127684547183080906746092419755782592518543281 : Int) * 3571833718700873146102201 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP1 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (9127684547183080906746092419755782592518543281) (12757996114048508195068386778553833188799137044401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12757996114048508195068386778553833188799137044401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12757996114048508195068386778553833188799137044401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9127684547183080906746092419755782592518543281 : Int) * 12757996114048508195068386778553833188799137044401 = (9127684547183080906746092419755782592518543281 : Int) * 12757996114048508195068386778553833188799137044401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP1 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 1 q11EdgeS005G002082P06LogP1 q11EdgeS005G002082P06LogP2 q11EdgeS005G002082P06LogP1_exact hBridge19
theorem q11EdgeS005G002082P06LogP3_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P06LogP3 := by
  have hBridge1 : q11EdgeS005G002082P06LogP3 = N3.frac (872049090893078589684401185024949209704835280327218106775514916093929) (45569440703213171933157417907640214174574232219042198361040931160620826601) := by simp only [q11EdgeS005G002082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP2 = N3.frac (9127684547183080906746092419755782592518543281) (12757996114048508195068386778553833188799137044401) := by simp only [q11EdgeS005G002082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (12757996114048508195068386778553833188799137044401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45569440703213171933157417907640214174574232219042198361040931160620826601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9127684547183080906746092419755782592518543281 : Int) * (95538916401553774932409 : Int) * (45569440703213171933157417907640214174574232219042198361040931160620826601 : Int) = (872049090893078589684401185024949209704835280327218106775514916093929 : Int) * 12757996114048508195068386778553833188799137044401 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP2 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (872049090893078589684401185024949209704835280327218106775514916093929) (45569440703213171933157417907640214174574232219042198361040931160620826601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45569440703213171933157417907640214174574232219042198361040931160620826601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45569440703213171933157417907640214174574232219042198361040931160620826601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (872049090893078589684401185024949209704835280327218106775514916093929 : Int) * 45569440703213171933157417907640214174574232219042198361040931160620826601 = (872049090893078589684401185024949209704835280327218106775514916093929 : Int) * 45569440703213171933157417907640214174574232219042198361040931160620826601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP2 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 2 q11EdgeS005G002082P06LogP2 q11EdgeS005G002082P06LogP3 q11EdgeS005G002082P06LogP2_exact hBridge19
theorem q11EdgeS005G002082P06LogP4_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P06LogP4 := by
  have hBridge1 : q11EdgeS005G002082P06LogP4 = N3.frac (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961) (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801) := by simp only [q11EdgeS005G002082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP3 = N3.frac (872049090893078589684401185024949209704835280327218106775514916093929) (45569440703213171933157417907640214174574232219042198361040931160620826601) := by simp only [q11EdgeS005G002082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (45569440703213171933157417907640214174574232219042198361040931160620826601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (872049090893078589684401185024949209704835280327218106775514916093929 : Int) * (95538916401553774932409 : Int) * (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 : Int) = (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961 : Int) * 45569440703213171933157417907640214174574232219042198361040931160620826601 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP3 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961) (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961 : Int) * 162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 = (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961 : Int) * 162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP3 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 3 q11EdgeS005G002082P06LogP3 q11EdgeS005G002082P06LogP4 q11EdgeS005G002082P06LogP3_exact hBridge19
theorem q11EdgeS005G002082P06LogP5_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P06LogP5 := by
  have hBridge1 : q11EdgeS005G002082P06LogP5 = N3.frac (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049) (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001) := by simp only [q11EdgeS005G002082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP4 = N3.frac (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961) (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801) := by simp only [q11EdgeS005G002082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83314625192884804735747630283292359956140106484240443752323095016909023912225615838270244961 : Int) * (95538916401553774932409 : Int) * (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 : Int) = (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049 : Int) * 162766464846076835724361618015066357388390936546163258645560663276699475238493626776509965845448801 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP4 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049) (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049 : Int) * 581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 = (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049 : Int) * 581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP4 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 4 q11EdgeS005G002082P06LogP4 q11EdgeS005G002082P06LogP5 q11EdgeS005G002082P06LogP4_exact hBridge19
theorem q11EdgeS005G002082P06LogP6_exact : (q11EdgeS005G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P06LogP6 := by
  have hBridge1 : q11EdgeS005G002082P06LogP6 = N3.frac (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041) (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201) := by simp only [q11EdgeS005G002082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P06LogP5 = N3.frac (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049) (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001) := by simp only [q11EdgeS005G002082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge10 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge9.trans hBridge8
  have hInt11 : (581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7959789011329807410606672697199586531957881808197783365309183238724697805252351552852337374934367010139753647841049 : Int) * (95538916401553774932409 : Int) * (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 : Int) = (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041 : Int) * 581374747410957566155624954336842662075028483945504087129415347528639781611179602702940037938454070067110463958168658911001 * 3571833718700873146102201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P06LogP5 * (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041) (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041 : Int) * 2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 = (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041 : Int) * 2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P06LogP5 * (q11EdgeS005G002082P06LogY ^ 2)) = q11EdgeS005G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06LogY ^ 2) 5 q11EdgeS005G002082P06LogP5 q11EdgeS005G002082P06LogP6 q11EdgeS005G002082P06LogP5_exact hBridge19
def q11EdgeS005G002082P06LogPositive : QI := ⟨((99804765293 : Rat) / 274877906944), ((399219061445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P06LogPositive_exact : logPos q11EdgeS005G002082P06LogArgument q11EdgeS005G002082P06LogK = q11EdgeS005G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P06LogArgument q11EdgeS005G002082P06LogK q11EdgeS005G002082P06LogDown q11EdgeS005G002082P06LogUp q11EdgeS005G002082P06LogY q11EdgeS005G002082P06LogH0 q11EdgeS005G002082P06LogP6 q11EdgeS005G002082P06LogPositive
    q11EdgeS005G002082P06LogDown_exact q11EdgeS005G002082P06LogUp_exact q11EdgeS005G002082P06LogY_exact q11EdgeS005G002082P06LogH0_exact q11EdgeS005G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06LogDown = N3.frac (790417926123) (1099511627776) := by simp only [q11EdgeS005G002082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P06LogUp = N3.frac (197604481531) (274877906944) := by simp only [q11EdgeS005G002082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P06LogY = N3.frac (-309093701653) (1889929553899) := by simp only [q11EdgeS005G002082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P06LogH0 = N3.frac (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788) (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315) := by simp only [q11EdgeS005G002082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P06LogP6 = N3.frac (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041) (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201) := by simp only [q11EdgeS005G002082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (790417926123 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889929553899 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-309093701653 : Int) * 1 < (0 : Int) * 1889929553899 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P06LogY) = N3.frac (309093701653) (1889929553899) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309093701653) (1889929553899))
  have hInt18 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-309093701653 : Int) * (184792566995254816263005475698033535431990305951683232803916844786096202635630279251819716181349796856086772309408564865034788 : Int) * (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) = (-57118218570523306844708746886513319519604416099817767393456415872134728260013737802675039410701270552267442177284072753275960973538104564 : Int) * 1889929553899 * 183133045434451633339021860616105438553633972442833787445765834471521531207521574851426111950613032071139796146823127556965315 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0) = N3.frac (-57118218570523306844708746886513319519604416099817767393456415872134728260013737802675039410701270552267442177284072753275960973538104564) (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-57118218570523306844708746886513319519604416099817767393456415872134728260013737802675039410701270552267442177284072753275960973538104564 : Int) * (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) = (-114236437141046613689417493773026639039208832199635534786912831744269456520027475605350078821402541104534884354568145506551921947076209128 : Int) * 1 * 346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) = N3.frac (-114236437141046613689417493773026639039208832199635534786912831744269456520027475605350078821402541104534884354568145506551921947076209128) (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3924578433610394798600125908287301782805758602233723131569910293311990797912789047422750092492091574240596899157550115251890460234682746751222861431017411820699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (309093701653 : Int) * (760469616927444843663120248544536181971065671681764464128552039147337046973404358955084565187671391964556186669672116041121737098750657041 : Int) * (3924578433610394798600125908287301782805758602233723131569910293311990797912789047422750092492091574240596899157550115251890460234682746751222861431017411820699 : Int) = (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 1889929553899 * 2076573926003661385744167112086688211621306871000692931404881496119449449606762137459560076478653310675166511278198643847964569828260999988509213201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) = N3.frac (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773) (3924578433610394798600125908287301782805758602233723131569910293311990797912789047422750092492091574240596899157550115251890460234682746751222861431017411820699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1889929553899 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-309093701653 : Int) * (-309093701653 : Int) * (3571833718700873146102201 : Int) = (95538916401553774932409 : Int) * 1889929553899 * 1889929553899 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) = N3.frac (95538916401553774932409) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P06LogY ^ 2) = (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogY) := pow_two q11EdgeS005G002082P06LogY
  have hBridge39 : (q11EdgeS005G002082P06LogY ^ 2) = N3.frac (95538916401553774932409) (3571833718700873146102201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3571833718700873146102201 - (95538916401553774932409 : Int) * 1) * (3571833718700873146102201 : Int) = (3476294802299319371169792 : Int) * 1 * 3571833718700873146102201 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2)) = N3.frac (3476294802299319371169792) (3571833718700873146102201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3924578433610394798600125908287301782805758602233723131569910293311990797912789047422750092492091574240596899157550115251890460234682746751222861431017411820699 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3571833718700873146102201 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3819604350153783324198495103819250476600842129332777161575120318340880008736710422644246206139372458086914016421310783731409704122546255437449003540795524907008 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3476294802299319371169792 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 3571833718700873146102201 * (3819604350153783324198495103819250476600842129332777161575120318340880008736710422644246206139372458086914016421310783731409704122546255437449003540795524907008 : Int) = (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 3924578433610394798600125908287301782805758602233723131569910293311990797912789047422750092492091574240596899157550115251890460234682746751222861431017411820699 * (3476294802299319371169792 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))) = N3.frac (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773) (3819604350153783324198495103819250476600842129332777161575120318340880008736710422644246206139372458086914016421310783731409704122546255437449003540795524907008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3819604350153783324198495103819250476600842129332777161575120318340880008736710422644246206139372458086914016421310783731409704122546255437449003540795524907008 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * (1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 : Int) = (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 1 * 3819604350153783324198495103819250476600842129332777161575120318340880008736710422644246206139372458086914016421310783731409704122546255437449003540795524907008 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2)))) = N3.frac (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773) (1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((197604481531 : Int) * 1099511627776 - (790417926123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (790417926123 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (790417926123 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (790417926123 : Int) = (1 : Int) * 1099511627776 * (790417926123 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) / q11EdgeS005G002082P06LogDown) = N3.frac (1) (790417926123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-114236437141046613689417493773026639039208832199635534786912831744269456520027475605350078821402541104534884354568145506551921947076209128 : Int) * 1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 - (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185) * (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) = (-9455226971778542260455419188614918464321851183945543566391006420496959115596843092543990376133929291218554435199507136290569144334671763089523698713585385599723 : Int) * 346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 * 1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) = N3.frac (-9455226971778542260455419188614918464321851183945543566391006420496959115596843092543990376133929291218554435199507136290569144334671763089523698713585385599723) (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9455226971778542260455419188614918464321851183945543566391006420496959115596843092543990376133929291218554435199507136290569144334671763089523698713585385599723 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560) * (2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000 : Int) = (991953175015300309039976237756466436453184578137936992722088711440930693938995391964017628493982853418525216647140438279136929813688316030921840803469287831372048530929225477 : Int) * 28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogK : Rat) * L2.lo)) = N3.frac (991953175015300309039976237756466436453184578137936992722088711440930693938995391964017628493982853418525216647140438279136929813688316030921840803469287831372048530929225477) (2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-114236437141046613689417493773026639039208832199635534786912831744269456520027475605350078821402541104534884354568145506551921947076209128 : Int) * 1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 + (235056368890742835054821717742688074113428290201273356035968084627091773706631493552592627419503331181695751513031008698947677686254337386468577788773 : Int) * 346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185) * (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) = (-9455226964726851193733134136970266932041208960542694860352805739417916576784089881345045569556150468633454499748634590899638883366241432501893577119528051936533 : Int) * 346108554862098474042109500863205108780417209324216119186780810199178163894804656752373688962782120421785014964231232569791431488166013185 * 1909802175076891662099247551909625238300421064666388580787560159170440004368355211322123103069686229043457008210655391865704852061273127718724501770397762453504 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) = N3.frac (-9455226964726851193733134136970266932041208960542694860352805739417916576784089881345045569556150468633454499748634590899638883366241432501893577119528051936533) (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (790417926123 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9455226964726851193733134136970266932041208960542694860352805739417916576784089881345045569556150468633454499748634590899638883366241432501893577119528051936533 : Int) * 790417926123 + (1 : Int) * 28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560) * (4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080 : Int) = (-1350746709241515471478289572051517786214554511012769800785414803724433320574551364195395468029445341172081221129987449128589957474915167849109006319960339008259 : Int) * 28647032626153374931488713278644378574506315969995828711813402387556600065525328169831846546045293435651855123159830877985572780919096915780867526555966436802560 * 790417926123 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) / q11EdgeS005G002082P06LogDown)) = N3.frac (-1350746709241515471478289572051517786214554511012769800785414803724433320574551364195395468029445341172081221129987449128589957474915167849109006319960339008259) (4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1350746709241515471478289572051517786214554511012769800785414803724433320574551364195395468029445341172081221129987449128589957474915167849109006319960339008259 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080) * (390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000 : Int) = (141707596527322623779502057371108093758376026728363766537709618122574603674269502732473049002380410279487238060345780616704861100014357099916529364969638130029659804347343469 : Int) * 4092433232307624990212673325520625510643759424285118387401914626793800009360761167118835220863613347950265017594261553997938968702728130825838218079423776686080 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) / q11EdgeS005G002082P06LogDown)) + ((q11EdgeS005G002082P06LogK : Rat) * L2.hi)) = N3.frac (141707596527322623779502057371108093758376026728363766537709618122574603674269502732473049002380410279487238060345780616704861100014357099916529364969638130029659804347343469) (390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (399219061172 : Int) * 2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000 ≤ (991953175015300309039976237756466436453184578137936992722088711440930693938995391964017628493982853418525216647140438279136929813688316030921840803469287831372048530929225477 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (991953175015300309039976237756466436453184578137936992722088711440930693938995391964017628493982853418525216647140438279136929813688316030921840803469287831372048530929225477 : Int) * 1099511627776 < ((399219061172 : Int)+1) * 2731993925681436055325385406364858491373664471625883933240261305576000219872029129965958265881089538159547340694411361502225187389287654474341156631085056000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogK : Rat) * L2.lo))) = N3.frac (399219061172) 1099511627776 := root129_rdn_cert (399219061172 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((399219061445 : Int)-1) * 390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000 < (141707596527322623779502057371108093758376026728363766537709618122574603674269502732473049002380410279487238060345780616704861100014357099916529364969638130029659804347343469 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (141707596527322623779502057371108093758376026728363766537709618122574603674269502732473049002380410279487238060345780616704861100014357099916529364969638130029659804347343469 : Int) * 1099511627776 ≤ (399219061445 : Int) * 390284846525919436475055058052122641624809210232269133320037329368000031410289875709422609411584219737078191527773051643175026769898236353477308090155008000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) / q11EdgeS005G002082P06LogDown)) + ((q11EdgeS005G002082P06LogK : Rat) * L2.hi))) = N3.frac (399219061445) 1099511627776 := root129_rup_cert (399219061445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P06LogPositive.lo = N3.frac (99804765293) (274877906944) := by simp only [q11EdgeS005G002082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P06LogPositive.hi = N3.frac (399219061445) (1099511627776) := by simp only [q11EdgeS005G002082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (399219061172 : Int) * 274877906944 = (99804765293 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogK : Rat) * L2.lo))) = q11EdgeS005G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (399219061445 : Int) * 1099511627776 = (399219061445 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P06LogY * q11EdgeS005G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P06LogY) * q11EdgeS005G002082P06LogP6) / ((1 : Rat) - (q11EdgeS005G002082P06LogY ^ 2))))) + ((q11EdgeS005G002082P06LogUp - q11EdgeS005G002082P06LogDown) / q11EdgeS005G002082P06LogDown)) + ((q11EdgeS005G002082P06LogK : Rat) * L2.hi))) = q11EdgeS005G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P06LogValue : QI := ⟨((99804765293 : Rat) / 274877906944), ((399219061445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P06LogValue_exact : logI q11EdgeS005G002082P06LogArgument = q11EdgeS005G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P06LogArgument q11EdgeS005G002082P06LogK q11EdgeS005G002082P06LogPositive q11EdgeS005G002082P06LogValue q11EdgeS005G002082P06LogK_exact q11EdgeS005G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06LogArgument = N3.frac (350018255497644651117398720638032324459441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (350018255497644651117398720638032324459441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P06LogPositive.lo = N3.frac (99804765293) (274877906944) := by simp only [q11EdgeS005G002082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P06LogPositive.hi = N3.frac (399219061445) (1099511627776) := by simp only [q11EdgeS005G002082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P06LogValue.lo = N3.frac (99804765293) (274877906944) := by simp only [q11EdgeS005G002082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P06LogValue.hi = N3.frac (399219061445) (1099511627776) := by simp only [q11EdgeS005G002082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (99804765293 : Int) * 274877906944 = (99804765293 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P06LogPositive.lo = q11EdgeS005G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (399219061445 : Int) * 1099511627776 = (399219061445 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P06LogPositive.hi = q11EdgeS005G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P06AtanMagnitude : Rat := ((77141751880709572243 : Rat) / 181493987212500000000)
def q11EdgeS005G002082P06AtanReduced : Rat := ((77141751880709572243 : Rat) / 181493987212500000000)
def q11EdgeS005G002082P06AtanRatio : Rat := ((-27210483451080855514 : Rat) / 440129726305709572243)
def q11EdgeS005G002082P06AtanDown : Rat := ((-67975965185 : Rat) / 1099511627776)
def q11EdgeS005G002082P06AtanUp : Rat := ((-132765557 : Rat) / 2147483648)
def q11EdgeS005G002082P06AtanIndex : Nat := 2
theorem q11EdgeS005G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P06AtanArgument = q11EdgeS005G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P06AtanArgument = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 181493987212500000000 ≤ (77141751880709572243 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P06AtanMagnitude = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77141751880709572243 : Int) * 181493987212500000000 = (77141751880709572243 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P06AtanArgument = q11EdgeS005G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P06AtanMagnitude = q11EdgeS005G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P06AtanMagnitude = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (77141751880709572243 : Int) * 1 ≤ (1 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P06AtanReduced = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77141751880709572243 : Int) * 181493987212500000000 = (77141751880709572243 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P06AtanMagnitude = q11EdgeS005G002082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P06AtanIndex_exact : atIdx q11EdgeS005G002082P06AtanReduced = q11EdgeS005G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P06AtanReduced = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 181493987212500000000 ≤ (77141751880709572243 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 181493987212500000000 ≤ (77141751880709572243 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (77141751880709572243 : Int) * 8 < (5 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G002082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G002082P06AtanIndex]
theorem q11EdgeS005G002082P06AtanRatio_exact : (q11EdgeS005G002082P06AtanReduced - (q11EdgeS005G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P06AtanReduced * ((q11EdgeS005G002082P06AtanIndex : Rat) / 4)) = q11EdgeS005G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P06AtanReduced = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G002082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77141751880709572243 : Int) * 2 - (1 : Int) * 181493987212500000000) * (181493987212500000000 : Int) = (-13605241725540427757 : Int) * 181493987212500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P06AtanReduced - ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13605241725540427757) (181493987212500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77141751880709572243 : Int) * (1 : Int) * (362987974425000000000 : Int) = (77141751880709572243 : Int) * 181493987212500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P06AtanReduced * ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (77141751880709572243) (362987974425000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 362987974425000000000 + (77141751880709572243 : Int) * 1) * (362987974425000000000 : Int) = (440129726305709572243 : Int) * 1 * 362987974425000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P06AtanReduced * ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (440129726305709572243) (362987974425000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (362987974425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (440129726305709572243 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (440129726305709572243 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-13605241725540427757 : Int) * 362987974425000000000 * (440129726305709572243 : Int) = (-27210483451080855514 : Int) * 181493987212500000000 * (440129726305709572243 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P06AtanReduced - ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P06AtanReduced * ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-27210483451080855514) (440129726305709572243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P06AtanRatio = N3.frac (-27210483451080855514) (440129726305709572243) := by simp only [q11EdgeS005G002082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (440129726305709572243 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (440129726305709572243 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-27210483451080855514 : Int) * 440129726305709572243 = (-27210483451080855514 : Int) * 440129726305709572243 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P06AtanReduced - ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P06AtanReduced * ((q11EdgeS005G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P06AtanDown_exact : rdn q11EdgeS005G002082P06AtanRatio = q11EdgeS005G002082P06AtanDown := by
  have hBridge1 : q11EdgeS005G002082P06AtanRatio = N3.frac (-27210483451080855514) (440129726305709572243) := by simp only [q11EdgeS005G002082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (440129726305709572243 : Nat) := by decide +kernel
  have hInt3 : (-67975965185 : Int) * 440129726305709572243 ≤ (-27210483451080855514 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27210483451080855514 : Int) * 1099511627776 < ((-67975965185 : Int)+1) * 440129726305709572243 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P06AtanRatio) = N3.frac (-67975965185) 1099511627776 := root129_rdn_cert (-67975965185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-67975965185 : Int) * 1099511627776 = (-67975965185 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P06AtanRatio) = q11EdgeS005G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P06AtanUp_exact : rup q11EdgeS005G002082P06AtanRatio = q11EdgeS005G002082P06AtanUp := by
  have hBridge1 : q11EdgeS005G002082P06AtanRatio = N3.frac (-27210483451080855514) (440129726305709572243) := by simp only [q11EdgeS005G002082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (440129726305709572243 : Nat) := by decide +kernel
  have hInt3 : ((-67975965184 : Int)-1) * 440129726305709572243 < (-27210483451080855514 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27210483451080855514 : Int) * 1099511627776 ≤ (-67975965184 : Int) * 440129726305709572243 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P06AtanRatio) = N3.frac (-67975965184) 1099511627776 := root129_rup_cert (-67975965184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P06AtanUp = N3.frac (-132765557) (2147483648) := by simp only [q11EdgeS005G002082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-67975965184 : Int) * 2147483648 = (-132765557 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P06AtanRatio) = q11EdgeS005G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P06AtanH0 : Rat := ((1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G002082P06AtanH1 : Rat := ((492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G002082P06AtanH2 : Rat := ((1221092084882135881438786880844643070512203835740002090309774193019778525893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G002082P06AtanH3 : Rat := ((144259875822679187920320605143361898372485839476799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G002082P06AtanH4 : Rat := ((13256597429175429933009911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P06AtanP1 : Rat := ((4620731842832332084225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082P06AtanP2 : Rat := ((21351162763364679694086143483330332493850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082P06AtanP3 : Rat := ((98657997662175144324053196607933518770955589317870182702068890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082P06AtanP4 : Rat := ((455872151347690465178721587390394175936514202177825438885663357394947323203439812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082P06AtanP5 : Rat := ((2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082P06AtanP6 : Rat := ((9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082P06AtanH6_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 6 0 = q11EdgeS005G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P06AtanH5_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 5 1 = q11EdgeS005G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4620731842832332084225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH6)) = q11EdgeS005G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 5 0 q11EdgeS005G002082P06AtanH6 q11EdgeS005G002082P06AtanH5 q11EdgeS005G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c23cdf215c4abf73 : q11EdgeS005G002082P06AtanH4 = N3.frac (13256597429175429933009911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanH4_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 4 2 = q11EdgeS005G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH4 = N3.frac (13256597429175429933009911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c23cdf215c4abf73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4620731842832332084225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4620731842832332084225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH5) = N3.frac (-4620731842832332084225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4620731842832332084225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256597429175429933009911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH5)) = N3.frac (13256597429175429933009911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256597429175429933009911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256597429175429933009911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH5)) = q11EdgeS005G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 4 1 q11EdgeS005G002082P06AtanH5 q11EdgeS005G002082P06AtanH4 q11EdgeS005G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f74b597de1e4f65 : q11EdgeS005G002082P06AtanH3 = N3.frac (144259875822679187920320605143361898372485839476799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanH3_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 3 3 = q11EdgeS005G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH3 = N3.frac (144259875822679187920320605143361898372485839476799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f74b597de1e4f65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH4 = N3.frac (13256597429175429933009911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c23cdf215c4abf73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4620731842832332084225 : Int) * (13256597429175429933009911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61255181868600140263456185078588653350211753975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH4) = N3.frac (-61255181868600140263456185078588653350211753975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61255181868600140263456185078588653350211753975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144259875822679187920320605143361898372485839476799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH4)) = N3.frac (144259875822679187920320605143361898372485839476799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144259875822679187920320605143361898372485839476799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144259875822679187920320605143361898372485839476799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH4)) = q11EdgeS005G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 3 2 q11EdgeS005G002082P06AtanH4 q11EdgeS005G002082P06AtanH3 q11EdgeS005G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf27200a028466f7 : q11EdgeS005G002082P06AtanH2 = N3.frac (1221092084882135881438786880844643070512203835740002090309774193019778525893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanH2_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 2 4 = q11EdgeS005G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH2 = N3.frac (1221092084882135881438786880844643070512203835740002090309774193019778525893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf27200a028466f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH3 = N3.frac (144259875822679187920320605143361898372485839476799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f74b597de1e4f65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4620731842832332084225 : Int) * (144259875822679187920320605143361898372485839476799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-666586201856891792487657434039892191248500958960369533699780895201395775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH3) = N3.frac (-666586201856891792487657434039892191248500958960369533699780895201395775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-666586201856891792487657434039892191248500958960369533699780895201395775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221092084882135881438786880844643070512203835740002090309774193019778525893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH3)) = N3.frac (1221092084882135881438786880844643070512203835740002090309774193019778525893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221092084882135881438786880844643070512203835740002090309774193019778525893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221092084882135881438786880844643070512203835740002090309774193019778525893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH3)) = q11EdgeS005G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 2 3 q11EdgeS005G002082P06AtanH3 q11EdgeS005G002082P06AtanH2 q11EdgeS005G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe4cc0e10593fa25 : q11EdgeS005G002082P06AtanH1 = N3.frac (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanH1_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 1 5 = q11EdgeS005G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH1 = N3.frac (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4cc0e10593fa25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH2 = N3.frac (1221092084882135881438786880844643070512203835740002090309774193019778525893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf27200a028466f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4620731842832332084225 : Int) * (1221092084882135881438786880844643070512203835740002090309774193019778525893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1128467815929081240875107617167661013465880001740798309748089748509947160069375258402083763867585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH2) = N3.frac (-1128467815929081240875107617167661013465880001740798309748089748509947160069375258402083763867585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1128467815929081240875107617167661013465880001740798309748089748509947160069375258402083763867585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH2)) = N3.frac (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH2)) = q11EdgeS005G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 1 4 q11EdgeS005G002082P06AtanH2 q11EdgeS005G002082P06AtanH1 q11EdgeS005G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bcda0d7be9c19cd0 : q11EdgeS005G002082P06AtanH0 = N3.frac (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanH0_exact : hsum (-q11EdgeS005G002082P06AtanDown ^ 2) 0 6 = q11EdgeS005G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge8 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (-4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P06AtanH0 = N3.frac (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcda0d7be9c19cd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P06AtanH1 = N3.frac (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4cc0e10593fa25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4620731842832332084225 : Int) * (492284537481801147792374906507998877459758864662645991548018521658422809495258591796902158318481471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2274714838076145274230342417652308104274956081898498390510171894681344913634699683693494503866386571468322186094473894975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH1) = N3.frac (-2274714838076145274230342417652308104274956081898498390510171894681344913634699683693494503866386571468322186094473894975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2274714838076145274230342417652308104274956081898498390510171894681344913634699683693494503866386571468322186094473894975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH1)) = N3.frac (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P06AtanDown ^ 2)) * q11EdgeS005G002082P06AtanH1)) = q11EdgeS005G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P06AtanDown ^ 2) 0 5 q11EdgeS005G002082P06AtanH1 q11EdgeS005G002082P06AtanH0 q11EdgeS005G002082P06AtanH1_exact hBridge33
theorem q11EdgeS005G002082P06AtanP0_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc6268450d3a9d5b : q11EdgeS005G002082P06AtanP1 = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP1_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP1 = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc6268450d3a9d5b
  have hBridge2 : q11EdgeS005G002082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP0 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4620731842832332084225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4620731842832332084225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP0 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 0 q11EdgeS005G002082P06AtanP0 q11EdgeS005G002082P06AtanP1 q11EdgeS005G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ca9e39a53ca2751 : q11EdgeS005G002082P06AtanP2 = N3.frac (21351162763364679694086143483330332493850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP2_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP2 = N3.frac (21351162763364679694086143483330332493850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ca9e39a53ca2751
  have hBridge2 : q11EdgeS005G002082P06AtanP1 = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc6268450d3a9d5b
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4620731842832332084225 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21351162763364679694086143483330332493850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP1 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (21351162763364679694086143483330332493850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21351162763364679694086143483330332493850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21351162763364679694086143483330332493850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP1 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 1 q11EdgeS005G002082P06AtanP1 q11EdgeS005G002082P06AtanP2 q11EdgeS005G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_466e3c22d1f2c986 : q11EdgeS005G002082P06AtanP3 = N3.frac (98657997662175144324053196607933518770955589317870182702068890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP3_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP3 = N3.frac (98657997662175144324053196607933518770955589317870182702068890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_466e3c22d1f2c986
  have hBridge2 : q11EdgeS005G002082P06AtanP2 = N3.frac (21351162763364679694086143483330332493850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ca9e39a53ca2751
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21351162763364679694086143483330332493850625 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (98657997662175144324053196607933518770955589317870182702068890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP2 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (98657997662175144324053196607933518770955589317870182702068890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98657997662175144324053196607933518770955589317870182702068890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (98657997662175144324053196607933518770955589317870182702068890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP2 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 2 q11EdgeS005G002082P06AtanP2 q11EdgeS005G002082P06AtanP3 q11EdgeS005G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7ec33778dc45840 : q11EdgeS005G002082P06AtanP4 = N3.frac (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP4_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP4 = N3.frac (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7ec33778dc45840
  have hBridge2 : q11EdgeS005G002082P06AtanP3 = N3.frac (98657997662175144324053196607933518770955589317870182702068890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_466e3c22d1f2c986
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98657997662175144324053196607933518770955589317870182702068890625 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP3 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP3 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 3 q11EdgeS005G002082P06AtanP3 q11EdgeS005G002082P06AtanP4 q11EdgeS005G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6882ca9cd81aec5c : q11EdgeS005G002082P06AtanP5 = N3.frac (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP5_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP5 = N3.frac (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6882ca9cd81aec5c
  have hBridge2 : q11EdgeS005G002082P06AtanP4 = N3.frac (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7ec33778dc45840
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (455872151347690465178721587390394175936514202177825438885663357394947323203439812890625 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP4 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP4 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 4 q11EdgeS005G002082P06AtanP4 q11EdgeS005G002082P06AtanP5 q11EdgeS005G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6436b8bbe3c55acd : q11EdgeS005G002082P06AtanP6 = N3.frac (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanP6_exact : (q11EdgeS005G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P06AtanP6 = N3.frac (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6436b8bbe3c55acd
  have hBridge2 : q11EdgeS005G002082P06AtanP5 = N3.frac (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6882ca9cd81aec5c
  have hBridge3 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67975965185 : Int) * (-67975965185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4620731842832332084225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P06AtanDown ^ 2) = (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanDown) := pow_two q11EdgeS005G002082P06AtanDown
  have hBridge10 : (q11EdgeS005G002082P06AtanDown ^ 2) = N3.frac (4620731842832332084225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2106462965992753563482468907229945179634848607689843958956592154433388809971047359360236763933847928212890625 : Int) * (4620731842832332084225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P06AtanP5 * (q11EdgeS005G002082P06AtanDown ^ 2)) = N3.frac (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P06AtanP5 * (q11EdgeS005G002082P06AtanDown ^ 2)) = q11EdgeS005G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P06AtanDown ^ 2) 5 q11EdgeS005G002082P06AtanP5 q11EdgeS005G002082P06AtanP6 q11EdgeS005G002082P06AtanP5_exact hBridge19
def q11EdgeS005G002082P06AtanSeries : QI := ⟨((-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165 : Rat) / (9009 * 2 ^ 520)), ((-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G002082P06AtanShifted : QI := ⟨((5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G002082P06AtanPositive : QI := ⟨((5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G002082P06AtanValue : QI := ⟨((441896379483 : Rat) / 1099511627776), ((441896379485 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_373897e0b92d5b2c : q11EdgeS005G002082P06AtanSeries.lo = N3.frac (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5b42e5a17d5f784 : q11EdgeS005G002082P06AtanSeries.hi = N3.frac (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanSeries_exact : atser q11EdgeS005G002082P06AtanRatio = q11EdgeS005G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P06AtanRatio q11EdgeS005G002082P06AtanDown q11EdgeS005G002082P06AtanUp q11EdgeS005G002082P06AtanH0 q11EdgeS005G002082P06AtanP6 q11EdgeS005G002082P06AtanSeries
    q11EdgeS005G002082P06AtanDown_exact q11EdgeS005G002082P06AtanUp_exact q11EdgeS005G002082P06AtanH0_exact q11EdgeS005G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06AtanDown = N3.frac (-67975965185) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P06AtanUp = N3.frac (-132765557) (2147483648) := by simp only [q11EdgeS005G002082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P06AtanH0 = N3.frac (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcda0d7be9c19cd0
  have hBridge7 : q11EdgeS005G002082P06AtanP6 = N3.frac (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6436b8bbe3c55acd
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-67975965185 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-67975965185 : Int) * (1787224450676151507357321643780434920806211158348753396001136762187987457144036248194650735319269130613612575991019539014593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-121488307036942824573906567412465815960881241831673382934723790766914259812039687537657597487297288282236146152643711056710722974944705 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) = N3.frac (-121488307036942824573906567412465815960881241831673382934723790766914259812039687537657597487297288282236146152643711056710722974944705) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082P06AtanDown) = N3.frac (67975965185) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67975965185) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67975965185 : Int) * (9733400502709756242869936358152510902256613337099793607242893648521106846402531213618857074290656731793562821914414683418212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) = N3.frac (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat)) = N3.frac (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-121488307036942824573906567412465815960881241831673382934723790766914259812039687537657597487297288282236146152643711056710722974944705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) - (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat))) = N3.frac (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-121488307036942824573906567412465815960881241831673382934723790766914259812039687537657597487297288282236146152643711056710722974944705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (661637293703859888525163198364940772012128486138702239116628502490528385728723604272831226341472640571185108989564607569689236248043212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1909314565056987270967105534748512578258683624168644337862289768565966177533958017358650452650985829783472506749334856451961203324511179376077312191970352771915 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) + (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat))) = N3.frac (-1909314565056987270967105534748512578258683624168644337862289768565966177533958017358650452650985829783472506749334856451961203324511179376077312191970352771915) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-132765557 : Int) * 1099511627776 - (-67975965185 : Int) * 2147483648) * (1099511627776 : Int) = (1 : Int) * 2147483648 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082P06AtanUp - q11EdgeS005G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1909314565056987270967105534748512578258683624168644337862289768565966177533958017358650452650985829783472506749334856451961203324511179376077312191970352771915 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) + (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P06AtanUp - q11EdgeS005G002082P06AtanDown)) = N3.frac (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082P06AtanSeries.lo = N3.frac (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_373897e0b92d5b2c
  have hBridge53 : q11EdgeS005G002082P06AtanSeries.hi = N3.frac (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5b42e5a17d5f784
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) - (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat))) = q11EdgeS005G002082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082P06AtanDown * q11EdgeS005G002082P06AtanH0) + (((-q11EdgeS005G002082P06AtanDown) * q11EdgeS005G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P06AtanUp - q11EdgeS005G002082P06AtanDown)) = q11EdgeS005G002082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d3c86a4e7314c5a8 : q11EdgeS005G002082P06AtanShifted.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4913b4c7dde02803 : q11EdgeS005G002082P06AtanShifted.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanShifted_exact : atanS q11EdgeS005G002082P06AtanReduced = q11EdgeS005G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P06AtanReduced q11EdgeS005G002082P06AtanRatio q11EdgeS005G002082P06AtanIndex q11EdgeS005G002082P06AtanSeries q11EdgeS005G002082P06AtanShifted
    q11EdgeS005G002082P06AtanIndex_exact q11EdgeS005G002082P06AtanRatio_exact q11EdgeS005G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P06AtanSeries.lo = N3.frac (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_373897e0b92d5b2c
  have hBridge9 : q11EdgeS005G002082P06AtanSeries.hi = N3.frac (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5b42e5a17d5f784
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1909314565056988187996394608298318074134876557976554346672371556807269593181062469230993072661901351927552216030414688114522262861057270965358751979863419178165 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G002082P06AtanSeries.lo) = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1909314565028863438277308760735995768815476988920155217195021043467876032484693043363623184179321992100973507581155975629488451058846088563182604029645984576331 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G002082P06AtanSeries.hi) = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P06AtanShifted.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3c86a4e7314c5a8
  have hBridge21 : q11EdgeS005G002082P06AtanShifted.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4913b4c7dde02803
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G002082P06AtanSeries.lo) = q11EdgeS005G002082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G002082P06AtanSeries.hi) = q11EdgeS005G002082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6979067769c3a138 : q11EdgeS005G002082P06AtanPositive.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c48d4f4e6bf3fdfe : q11EdgeS005G002082P06AtanPositive.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P06AtanPositive_exact : atanP q11EdgeS005G002082P06AtanMagnitude = q11EdgeS005G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P06AtanMagnitude q11EdgeS005G002082P06AtanReduced q11EdgeS005G002082P06AtanShifted q11EdgeS005G002082P06AtanPositive
    q11EdgeS005G002082P06AtanReduced_exact q11EdgeS005G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06AtanMagnitude = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (77141751880709572243 : Int) * 1 ≤ (1 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P06AtanShifted.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3c86a4e7314c5a8
  have hBridge10 : q11EdgeS005G002082P06AtanShifted.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4913b4c7dde02803
  have hBridge11 : q11EdgeS005G002082P06AtanPositive.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6979067769c3a138
  have hBridge12 : q11EdgeS005G002082P06AtanPositive.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48d4f4e6bf3fdfe
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P06AtanShifted.lo = q11EdgeS005G002082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P06AtanShifted.hi = q11EdgeS005G002082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P06AtanValue_exact : atanI q11EdgeS005G002082P06AtanArgument = q11EdgeS005G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P06AtanArgument q11EdgeS005G002082P06AtanMagnitude q11EdgeS005G002082P06AtanPositive q11EdgeS005G002082P06AtanValue
    q11EdgeS005G002082P06AtanMagnitude_exact q11EdgeS005G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06AtanArgument = N3.frac (77141751880709572243) (181493987212500000000) := by simp only [q11EdgeS005G002082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 181493987212500000000 ≤ (77141751880709572243 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P06AtanPositive.lo = N3.frac (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6979067769c3a138
  have hBridge10 : q11EdgeS005G002082P06AtanPositive.hi = N3.frac (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48d4f4e6bf3fdfe
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (441896379483 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2586751356934875426514583128216032088404741731958701322820647987847213958713313048004577958908089771798776929652185539775154600369112494500241357905472876324392176848667148288 rfl
  have hInt13 : (5926046296506771902012060275777339849038891170967255180530473102349426115452033088753973795136187960214824902908914996104917890463361564296100815781708848754179130639681163463 : Int) * 1099511627776 < ((441896379483 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12158236636333295626959829861143888292755122364442284021406837979741820727191543484467112171973945504087392139000408800085864531741828258508476994620871315675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P06AtanPositive.lo) = N3.frac (441896379483) 1099511627776 := root129_rdn_cert (441896379483 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((441896379485 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 517446432119814193962173887049905906996693731520340490357983989935639120684819702799045784453009481560308161035690663126157553039258661114540123252956792326031576263406125055 rfl
  have hInt17 : (1185209259304036565551605659493387265765394614999979248197973576754302287748856437937340242402042479958897137940965188640532475171841977998151853748646205311433030308695407781 : Int) * 1099511627776 ≤ (441896379485 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2431551166533820016732708710822078169235279087759856578487513203582167816496151603695292241723397573616925652694828204846046273382929489487203547252312046073968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G002082P06AtanPositive.hi) = N3.frac (441896379485) 1099511627776 := root129_rup_cert (441896379485 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P06AtanValue.lo = N3.frac (441896379483) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P06AtanValue.hi = N3.frac (441896379485) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (441896379483 : Int) * 1099511627776 = (441896379483 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P06AtanPositive.lo) = q11EdgeS005G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (441896379485 : Int) * 1099511627776 = (441896379485 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P06AtanPositive.hi) = q11EdgeS005G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P06 : EV := ⟨⟨((32776987739 : Rat) / 549755813888), ((65553975545 : Rat) / 1099511627776)⟩, ⟨((99804765293 : Rat) / 549755813888), ((399219061445 : Rat) / 2199023255552)⟩, ⟨((441896379483 : Rat) / 1099511627776), ((441896379485 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082P06AtU_exact : edge q11EdgeS005G002082P06U q11EdgeS005G002082Y = q11EdgeS005G002082P06 := by
  refine q11Edge082_exact q11EdgeS005G002082P06U q11EdgeS005G002082Y q11EdgeS005G002082P06LogArgument q11EdgeS005G002082P06AtanArgument q11EdgeS005G002082P06LogValue q11EdgeS005G002082P06AtanValue q11EdgeS005G002082P06
    q11EdgeS005G002082P06LogArgument_exact q11EdgeS005G002082P06AtanArgument_exact q11EdgeS005G002082P06LogValue_exact q11EdgeS005G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P06U = N3.frac (231425255642128716729) (493403098902687605000) := by simp only [q11EdgeS005G002082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (493403098902687605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (231425255642128716729 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P06LogValue.lo = N3.frac (99804765293) (274877906944) := by simp only [q11EdgeS005G002082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P06LogValue.hi = N3.frac (399219061445) (1099511627776) := by simp only [q11EdgeS005G002082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (99804765293 : Int) * (549755813888 : Int) = (99804765293 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) = N3.frac (99804765293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (399219061445 : Int) * (2199023255552 : Int) = (399219061445 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) = N3.frac (399219061445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P06AtanValue.lo = N3.frac (441896379483) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P06AtanValue.hi = N3.frac (441896379485) (1099511627776) := by simp only [q11EdgeS005G002082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((99804765293 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-449951048595 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-449951048595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (231425255642128716729 : Int) * (-449951048595 : Int) * (54250244442421676799476891648000 : Int) = (-20826007289508351230035053689151 : Int) * 493403098902687605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-20826007289508351230035053689151) (54250244442421676799476891648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (441896379483 : Int) * (3390640277651354799967305728 : Int) = (1503778797133830925521328125 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.lo) = N3.frac (1503778797133830925521328125) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-20826007289508351230035053689151 : Int) * 3390640277651354799967305728 + (1503778797133830925521328125 : Int) * 54250244442421676799476891648000) * (54250244442421676799476891648000 : Int) = (3234453464632943578306196310849 : Int) * 54250244442421676799476891648000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.lo)) = N3.frac (3234453464632943578306196310849) (54250244442421676799476891648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((399219061445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1799804194107 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1799804194107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (231425255642128716729 : Int) * (-1799804194107 : Int) * (1085004888848433535989537832960000 : Int) = (-416520145726987929810399934116003 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-416520145726987929810399934116003) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (441896379485 : Int) * (3390640277651354799967305728 : Int) = (1503778797140636950041796875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.hi) = N3.frac (1503778797140636950041796875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-416520145726987929810399934116003 : Int) * 3390640277651354799967305728 + (1503778797140636950041796875 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (64689069358015894202975065883997 : Int) * 1085004888848433535989537832960000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.hi)) = N3.frac (64689069358015894202975065883997) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54250244442421676799476891648000 : Nat) := by decide +kernel
  have hInt79 : (65553975478 : Int) * 54250244442421676799476891648000 ≤ (3234453464632943578306196310849 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3234453464632943578306196310849 : Int) * 1099511627776 < ((65553975478 : Int)+1) * 54250244442421676799476891648000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.lo))) = N3.frac (65553975478) 1099511627776 := root129_rdn_cert (65553975478 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt83 : ((65553975545 : Int)-1) * 1085004888848433535989537832960000 < (64689069358015894202975065883997 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (64689069358015894202975065883997 : Int) * 1099511627776 ≤ (65553975545 : Int) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.hi))) = N3.frac (65553975545) 1099511627776 := root129_rup_cert (65553975545 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P06.g.lo = N3.frac (32776987739) (549755813888) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (65553975478 : Int) * 549755813888 = (32776987739 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.lo))) = q11EdgeS005G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P06.g.hi = N3.frac (65553975545) (1099511627776) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (65553975545 : Int) * 1099511627776 = (65553975545 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P06AtanValue.hi))) = q11EdgeS005G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P06.l.lo = N3.frac (99804765293) (549755813888) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (99804765293 : Int) * 549755813888 = (99804765293 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.lo) = q11EdgeS005G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P06.l.hi = N3.frac (399219061445) (2199023255552) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (399219061445 : Int) * 2199023255552 = (399219061445 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P06LogValue.hi) = q11EdgeS005G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P06.a.lo = N3.frac (441896379483) (1099511627776) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (441896379483 : Int) * 1099511627776 = (441896379483 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P06AtanValue.lo = q11EdgeS005G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P06.a.hi = N3.frac (441896379485) (1099511627776) := by simp only [q11EdgeS005G002082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (441896379485 : Int) * 1099511627776 = (441896379485 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P06AtanValue.hi = q11EdgeS005G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P06_exact : edge (q11EdgeS005G002082X - pinnedEdge 6) q11EdgeS005G002082Y = q11EdgeS005G002082P06 := by
  rw [q11EdgeS005G002082P06U_exact]
  exact q11EdgeS005G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
