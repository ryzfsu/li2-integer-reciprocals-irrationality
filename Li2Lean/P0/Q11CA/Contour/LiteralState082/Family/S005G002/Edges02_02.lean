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

def q11EdgeS005G002082P02U : Rat := ((478126805093472519229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082P02LogArgument : Rat := ((525065848297511480638669028541015774754441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082P02AtanArgument : Rat := ((478126805093472519229 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082P02U_exact : q11EdgeS005G002082X - pinnedEdge 2 = q11EdgeS005G002082P02U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (16 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (478126805093472519229 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 2) = N3.frac (478126805093472519229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P02U = N3.frac (478126805093472519229) (493403098902687605000) := by simp only [q11EdgeS005G002082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (478126805093472519229 : Int) * 493403098902687605000 = (478126805093472519229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 2) = q11EdgeS005G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P02LogArgument_exact : q11EdgeS005G002082P02U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P02LogArgument := by
  have hBridge1 : q11EdgeS005G002082P02U = N3.frac (478126805093472519229) (493403098902687605000) := by simp only [q11EdgeS005G002082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (478126805093472519229 : Int) * (478126805093472519229 : Int) * (243446618006775326481245492220636025000000 : Int) = (228605241748891458957262778541015774754441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02U * q11EdgeS005G002082P02U) = N3.frac (228605241748891458957262778541015774754441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02U ^ 2) = (q11EdgeS005G002082P02U * q11EdgeS005G002082P02U) := pow_two q11EdgeS005G002082P02U
  have hBridge8 : (q11EdgeS005G002082P02U ^ 2) = N3.frac (228605241748891458957262778541015774754441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((228605241748891458957262778541015774754441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P02U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P02LogArgument = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 = (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P02U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P02AtanArgument_exact : q11EdgeS005G002082P02U / q11EdgeS005G002082Y = q11EdgeS005G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P02U = N3.frac (478126805093472519229) (493403098902687605000) := by simp only [q11EdgeS005G002082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (478126805093472519229 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (478126805093472519229 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02U / q11EdgeS005G002082Y) = N3.frac (478126805093472519229) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P02AtanArgument = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (478126805093472519229 : Int) * 544481961637500000000 = (478126805093472519229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P02U / q11EdgeS005G002082Y) = q11EdgeS005G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P02LogK : Int := 1
def q11EdgeS005G002082P02LogDown : Rat := ((296428437925 : Rat) / 274877906944)
def q11EdgeS005G002082P02LogUp : Rat := ((1185713751701 : Rat) / 1099511627776)
def q11EdgeS005G002082P02LogY : Rat := ((21550530981 : Rat) / 571306344869)
theorem q11EdgeS005G002082P02LogK_exact : logRed q11EdgeS005G002082P02LogArgument = q11EdgeS005G002082P02LogK := by
  have hBridge1 : q11EdgeS005G002082P02LogArgument = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-107712656981663322042867738975602959864839 : Int) * 525065848297511480638669028541015774754441 + (232314739360568633964353788565013503656711 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P02LogArgument.num = (525065848297511480638669028541015774754441 : Int) ∧ q11EdgeS005G002082P02LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (-107712656981663322042867738975602959864839) (232314739360568633964353788565013503656711) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 525065848297511480638669028541015774754441 := by decide +kernel
  have hInt6 : (525065848297511480638669028541015774754441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 525065848297511480638669028541015774754441 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (525065848297511480638669028541015774754441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P02LogArgument / pow2z (1 : Int)) = N3.frac (525065848297511480638669028541015774754441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (525065848297511480638669028541015774754441 : Int) * 3 ≤ (4 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 486893236013550652962490984441272050000000 ≤ (525065848297511480638669028541015774754441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 525065848297511480638669028541015774754441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P02LogDown_exact : rdn (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK) = q11EdgeS005G002082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogArgument = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (525065848297511480638669028541015774754441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK) = N3.frac (525065848297511480638669028541015774754441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : (1185713751700 : Int) * 486893236013550652962490984441272050000000 ≤ (525065848297511480638669028541015774754441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (525065848297511480638669028541015774754441 : Int) * 1099511627776 < ((1185713751700 : Int)+1) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK)) = N3.frac (1185713751700) 1099511627776 := root129_rdn_cert (1185713751700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P02LogDown = N3.frac (296428437925) (274877906944) := by simp only [q11EdgeS005G002082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185713751700 : Int) * 274877906944 = (296428437925 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK)) = q11EdgeS005G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P02LogUp_exact : rup (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK) = q11EdgeS005G002082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogArgument = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (525065848297511480638669028541015774754441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (525065848297511480638669028541015774754441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK) = N3.frac (525065848297511480638669028541015774754441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : ((1185713751701 : Int)-1) * 486893236013550652962490984441272050000000 < (525065848297511480638669028541015774754441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (525065848297511480638669028541015774754441 : Int) * 1099511627776 ≤ (1185713751701 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK)) = N3.frac (1185713751701) 1099511627776 := root129_rup_cert (1185713751701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P02LogUp = N3.frac (1185713751701) (1099511627776) := by simp only [q11EdgeS005G002082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185713751701 : Int) * 1099511627776 = (1185713751701 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P02LogArgument / pow2z q11EdgeS005G002082P02LogK)) = q11EdgeS005G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P02LogY_exact : logCoordinate q11EdgeS005G002082P02LogDown = q11EdgeS005G002082P02LogY := by
  have hBridge1 : q11EdgeS005G002082P02LogDown = N3.frac (296428437925) (274877906944) := by simp only [q11EdgeS005G002082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((296428437925 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (21550530981 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P02LogDown - (1 : Rat)) = N3.frac (21550530981) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((296428437925 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (571306344869 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P02LogDown + (1 : Rat)) = N3.frac (571306344869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21550530981 : Int) * 274877906944 * (571306344869 : Int) = (21550530981 : Int) * 274877906944 * (571306344869 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P02LogDown - (1 : Rat)) / (q11EdgeS005G002082P02LogDown + (1 : Rat))) = N3.frac (21550530981) (571306344869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P02LogDown = ((q11EdgeS005G002082P02LogDown - (1 : Rat)) / (q11EdgeS005G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P02LogDown = N3.frac (21550530981) (571306344869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21550530981 : Int) * 571306344869 = (21550530981 : Int) * 571306344869 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P02LogDown = q11EdgeS005G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P02LogH0 : Rat := ((203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716 : Rat) / 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055)
def q11EdgeS005G002082P02LogH1 : Rat := ((624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903 : Rat) / 1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765)
def q11EdgeS005G002082P02LogH2 : Rat := ((382867617084757907419332531126723842885687582924833557302498693720817056 : Rat) / 1912392242747491724451961517677350409518966984147665339861168226101585455)
def q11EdgeS005G002082P02LogH3 : Rat := ((1173139897817734247460487173360171086921653589191 : Rat) / 8202890504280731632425373543776808381719508833917)
def q11EdgeS005G002082P02LogH4 : Rat := ((3594480165033411756300020 : Rat) / 32312703029070099500088939)
def q11EdgeS005G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P02LogP1 : Rat := ((464425385563040822361 : Rat) / 326390939687576762627161)
def q11EdgeS005G002082P02LogP2 : Rat := ((215690938755379126708463035614951157614321 : Rat) / 106531045510139371849680175893205303658694919921)
def q11EdgeS005G002082P02LogP3 : Rat := ((100172347393921175275186477388009449802239243068601222710631881 : Rat) / 34770768049954394990035663957770007445799399711775733452021240474574281)
def q11EdgeS005G002082P02LogP4 : Rat := ((46522581061176709341336114447072697814214706221735636505467356499663468816184291041 : Rat) / 11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241)
def q11EdgeS005G002082P02LogP5 : Rat := ((21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801 : Rat) / 3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801)
def q11EdgeS005G002082P02LogP6 : Rat := ((10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161 : Rat) / 1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961)
theorem q11EdgeS005G002082P02LogH6_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 6 0 = q11EdgeS005G002082P02LogH6 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P02LogH5_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 5 1 = q11EdgeS005G002082P02LogH5 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 326390939687576762627161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH6)) = q11EdgeS005G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 5 0 q11EdgeS005G002082P02LogH6 q11EdgeS005G002082P02LogH5 q11EdgeS005G002082P02LogH6_exact hBridge32
theorem q11EdgeS005G002082P02LogH4_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 4 2 = q11EdgeS005G002082P02LogH4 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH4 = N3.frac (3594480165033411756300020) (32312703029070099500088939) := by simp only [q11EdgeS005G002082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3590300336563344388898771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (1 : Int) * (3590300336563344388898771 : Int) = (464425385563040822361 : Int) * 326390939687576762627161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH5) = N3.frac (464425385563040822361) (3590300336563344388898771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3590300336563344388898771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32312703029070099500088939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3590300336563344388898771 + (464425385563040822361 : Int) * 9) * (32312703029070099500088939 : Int) = (3594480165033411756300020 : Int) * 9 * 3590300336563344388898771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH5)) = N3.frac (3594480165033411756300020) (32312703029070099500088939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32312703029070099500088939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32312703029070099500088939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3594480165033411756300020 : Int) * 32312703029070099500088939 = (3594480165033411756300020 : Int) * 32312703029070099500088939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH5)) = q11EdgeS005G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 4 1 q11EdgeS005G002082P02LogH5 q11EdgeS005G002082P02LogH4 q11EdgeS005G002082P02LogH5_exact hBridge32
theorem q11EdgeS005G002082P02LogH3_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 3 3 = q11EdgeS005G002082P02LogH3 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH3 = N3.frac (1173139897817734247460487173360171086921653589191) (8202890504280731632425373543776808381719508833917) := by simp only [q11EdgeS005G002082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH4 = N3.frac (3594480165033411756300020) (32312703029070099500088939) := by simp only [q11EdgeS005G002082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32312703029070099500088939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1171841500611533090346481934825258340245644119131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (3594480165033411756300020 : Int) * (1171841500611533090346481934825258340245644119131 : Int) = (185485315171593873429319790701820953715638580 : Int) * 326390939687576762627161 * 32312703029070099500088939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH4) = N3.frac (185485315171593873429319790701820953715638580) (1171841500611533090346481934825258340245644119131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1171841500611533090346481934825258340245644119131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8202890504280731632425373543776808381719508833917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1171841500611533090346481934825258340245644119131 + (185485315171593873429319790701820953715638580 : Int) * 7) * (8202890504280731632425373543776808381719508833917 : Int) = (1173139897817734247460487173360171086921653589191 : Int) * 7 * 1171841500611533090346481934825258340245644119131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH4)) = N3.frac (1173139897817734247460487173360171086921653589191) (8202890504280731632425373543776808381719508833917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8202890504280731632425373543776808381719508833917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8202890504280731632425373543776808381719508833917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1173139897817734247460487173360171086921653589191 : Int) * 8202890504280731632425373543776808381719508833917 = (1173139897817734247460487173360171086921653589191 : Int) * 8202890504280731632425373543776808381719508833917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH4)) = q11EdgeS005G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 3 2 q11EdgeS005G002082P02LogH4 q11EdgeS005G002082P02LogH3 q11EdgeS005G002082P02LogH4_exact hBridge32
theorem q11EdgeS005G002082P02LogH2_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 2 4 = q11EdgeS005G002082P02LogH2 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH2 = N3.frac (382867617084757907419332531126723842885687582924833557302498693720817056) (1912392242747491724451961517677350409518966984147665339861168226101585455) := by simp only [q11EdgeS005G002082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH3 = N3.frac (1173139897817734247460487173360171086921653589191) (8202890504280731632425373543776808381719508833917) := by simp only [q11EdgeS005G002082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8202890504280731632425373543776808381719508833917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (382478448549498344890392303535470081903793396829533067972233645220317091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (1173139897817734247460487173360171086921653589191 : Int) * (382478448549498344890392303535470081903793396829533067972233645220317091 : Int) = (77833707051912505788045518250752196378837219060097866053009700099993 : Int) * 326390939687576762627161 * 8202890504280731632425373543776808381719508833917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH3) = N3.frac (77833707051912505788045518250752196378837219060097866053009700099993) (382478448549498344890392303535470081903793396829533067972233645220317091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (382478448549498344890392303535470081903793396829533067972233645220317091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1912392242747491724451961517677350409518966984147665339861168226101585455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 382478448549498344890392303535470081903793396829533067972233645220317091 + (77833707051912505788045518250752196378837219060097866053009700099993 : Int) * 5) * (1912392242747491724451961517677350409518966984147665339861168226101585455 : Int) = (382867617084757907419332531126723842885687582924833557302498693720817056 : Int) * 5 * 382478448549498344890392303535470081903793396829533067972233645220317091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH3)) = N3.frac (382867617084757907419332531126723842885687582924833557302498693720817056) (1912392242747491724451961517677350409518966984147665339861168226101585455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1912392242747491724451961517677350409518966984147665339861168226101585455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1912392242747491724451961517677350409518966984147665339861168226101585455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (382867617084757907419332531126723842885687582924833557302498693720817056 : Int) * 1912392242747491724451961517677350409518966984147665339861168226101585455 = (382867617084757907419332531126723842885687582924833557302498693720817056 : Int) * 1912392242747491724451961517677350409518966984147665339861168226101585455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH3)) = q11EdgeS005G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 2 3 q11EdgeS005G002082P02LogH3 q11EdgeS005G002082P02LogH2 q11EdgeS005G002082P02LogH3_exact hBridge32
theorem q11EdgeS005G002082P02LogH1_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 1 5 = q11EdgeS005G002082P02LogH1 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH1 = N3.frac (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903) (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765) := by simp only [q11EdgeS005G002082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH2 = N3.frac (382867617084757907419332531126723842885687582924833557302498693720817056) (1912392242747491724451961517677350409518966984147665339861168226101585455) := by simp only [q11EdgeS005G002082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1912392242747491724451961517677350409518966984147665339861168226101585455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (382867617084757907419332531126723842885687582924833557302498693720817056 : Int) * (624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255 : Int) = (177813440684191366763816412843531696116175189091688946918057185045935425100063662155074989216 : Int) * 326390939687576762627161 * 1912392242747491724451961517677350409518966984147665339861168226101585455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH2) = N3.frac (177813440684191366763816412843531696116175189091688946918057185045935425100063662155074989216) (624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255 + (177813440684191366763816412843531696116175189091688946918057185045935425100063662155074989216 : Int) * 3) * (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 : Int) = (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903 : Int) * 3 * 624187501161586230980221155020811081467145164970424661664522743940666306699074381065293145543255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH2)) = N3.frac (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903) (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903 : Int) * 1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 = (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903 : Int) * 1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH2)) = q11EdgeS005G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 1 4 q11EdgeS005G002082P02LogH2 q11EdgeS005G002082P02LogH1 q11EdgeS005G002082P02LogH2_exact hBridge32
theorem q11EdgeS005G002082P02LogH0_exact : hsum (q11EdgeS005G002082P02LogY ^ 2) 0 6 = q11EdgeS005G002082P02LogH0 := by
  have hBridge1 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge8 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P02LogH0 = N3.frac (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716) (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055) := by simp only [q11EdgeS005G002082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P02LogH1 = N3.frac (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903) (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765) := by simp only [q11EdgeS005G002082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (464425385563040822361 : Int) * (624720941483638805080512604259341676555493690537699728505276915495804112974374572051758370510903 : Int) * (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) = (96712088039281605296514391489906866499478706659109231599384001807216279627164819191135376639722750820393052278900661 : Int) * 326390939687576762627161 * 1872562503484758692940663465062433244401435494911273984993568231821998920097223143195879436629765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH1) = N3.frac (96712088039281605296514391489906866499478706659109231599384001807216279627164819191135376639722750820393052278900661) (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 + (96712088039281605296514391489906866499478706659109231599384001807216279627164819191135376639722750820393052278900661 : Int) * 1) * (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) = (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716 : Int) * 1 * 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH1)) = N3.frac (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716) (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716 : Int) * 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 = (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716 : Int) * 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P02LogY ^ 2) * q11EdgeS005G002082P02LogH1)) = q11EdgeS005G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 0 5 q11EdgeS005G002082P02LogH1 q11EdgeS005G002082P02LogH0 q11EdgeS005G002082P02LogH1_exact hBridge32
theorem q11EdgeS005G002082P02LogP0_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P02LogP0 := by
  have hBridge1 : q11EdgeS005G002082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P02LogP1_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P02LogP1 := by
  have hBridge1 : q11EdgeS005G002082P02LogP1 = N3.frac (464425385563040822361) (326390939687576762627161) := by simp only [q11EdgeS005G002082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (464425385563040822361 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 1 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP0 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464425385563040822361 : Int) * 326390939687576762627161 = (464425385563040822361 : Int) * 326390939687576762627161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP0 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 0 q11EdgeS005G002082P02LogP0 q11EdgeS005G002082P02LogP1 q11EdgeS005G002082P02LogP0_exact hBridge19
theorem q11EdgeS005G002082P02LogP2_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P02LogP2 := by
  have hBridge1 : q11EdgeS005G002082P02LogP2 = N3.frac (215690938755379126708463035614951157614321) (106531045510139371849680175893205303658694919921) := by simp only [q11EdgeS005G002082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP1 = N3.frac (464425385563040822361) (326390939687576762627161) := by simp only [q11EdgeS005G002082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106531045510139371849680175893205303658694919921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (464425385563040822361 : Int) * (464425385563040822361 : Int) * (106531045510139371849680175893205303658694919921 : Int) = (215690938755379126708463035614951157614321 : Int) * 326390939687576762627161 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP1 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (215690938755379126708463035614951157614321) (106531045510139371849680175893205303658694919921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106531045510139371849680175893205303658694919921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (106531045510139371849680175893205303658694919921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (215690938755379126708463035614951157614321 : Int) * 106531045510139371849680175893205303658694919921 = (215690938755379126708463035614951157614321 : Int) * 106531045510139371849680175893205303658694919921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP1 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 1 q11EdgeS005G002082P02LogP1 q11EdgeS005G002082P02LogP2 q11EdgeS005G002082P02LogP1_exact hBridge19
theorem q11EdgeS005G002082P02LogP3_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P02LogP3 := by
  have hBridge1 : q11EdgeS005G002082P02LogP3 = N3.frac (100172347393921175275186477388009449802239243068601222710631881) (34770768049954394990035663957770007445799399711775733452021240474574281) := by simp only [q11EdgeS005G002082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP2 = N3.frac (215690938755379126708463035614951157614321) (106531045510139371849680175893205303658694919921) := by simp only [q11EdgeS005G002082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (106531045510139371849680175893205303658694919921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34770768049954394990035663957770007445799399711775733452021240474574281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (215690938755379126708463035614951157614321 : Int) * (464425385563040822361 : Int) * (34770768049954394990035663957770007445799399711775733452021240474574281 : Int) = (100172347393921175275186477388009449802239243068601222710631881 : Int) * 106531045510139371849680175893205303658694919921 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP2 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (100172347393921175275186477388009449802239243068601222710631881) (34770768049954394990035663957770007445799399711775733452021240474574281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34770768049954394990035663957770007445799399711775733452021240474574281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34770768049954394990035663957770007445799399711775733452021240474574281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100172347393921175275186477388009449802239243068601222710631881 : Int) * 34770768049954394990035663957770007445799399711775733452021240474574281 = (100172347393921175275186477388009449802239243068601222710631881 : Int) * 34770768049954394990035663957770007445799399711775733452021240474574281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP2 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 2 q11EdgeS005G002082P02LogP2 q11EdgeS005G002082P02LogP3 q11EdgeS005G002082P02LogP2_exact hBridge19
theorem q11EdgeS005G002082P02LogP4_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P02LogP4 := by
  have hBridge1 : q11EdgeS005G002082P02LogP4 = N3.frac (46522581061176709341336114447072697814214706221735636505467356499663468816184291041) (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241) := by simp only [q11EdgeS005G002082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP3 = N3.frac (100172347393921175275186477388009449802239243068601222710631881) (34770768049954394990035663957770007445799399711775733452021240474574281) := by simp only [q11EdgeS005G002082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (34770768049954394990035663957770007445799399711775733452021240474574281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (100172347393921175275186477388009449802239243068601222710631881 : Int) * (464425385563040822361 : Int) * (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 : Int) = (46522581061176709341336114447072697814214706221735636505467356499663468816184291041 : Int) * 34770768049954394990035663957770007445799399711775733452021240474574281 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP3 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (46522581061176709341336114447072697814214706221735636505467356499663468816184291041) (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46522581061176709341336114447072697814214706221735636505467356499663468816184291041 : Int) * 11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 = (46522581061176709341336114447072697814214706221735636505467356499663468816184291041 : Int) * 11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP3 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 3 q11EdgeS005G002082P02LogP3 q11EdgeS005G002082P02LogP4 q11EdgeS005G002082P02LogP3_exact hBridge19
theorem q11EdgeS005G002082P02LogP5_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P02LogP5 := by
  have hBridge1 : q11EdgeS005G002082P02LogP5 = N3.frac (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801) (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801) := by simp only [q11EdgeS005G002082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP4 = N3.frac (46522581061176709341336114447072697814214706221735636505467356499663468816184291041) (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241) := by simp only [q11EdgeS005G002082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46522581061176709341336114447072697814214706221735636505467356499663468816184291041 : Int) * (464425385563040822361 : Int) * (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 : Int) = (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801 : Int) * 11348863657483386017822202818560201481220821181280448393900413526193932849074079655732602646241 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP4 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801) (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801 : Int) * 3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 = (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801 : Int) * 3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP4 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 4 q11EdgeS005G002082P02LogP4 q11EdgeS005G002082P02LogP5 q11EdgeS005G002082P02LogP4_exact hBridge19
theorem q11EdgeS005G002082P02LogP6_exact : (q11EdgeS005G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P02LogP6 := by
  have hBridge1 : q11EdgeS005G002082P02LogP6 = N3.frac (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161) (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961) := by simp only [q11EdgeS005G002082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P02LogP5 = N3.frac (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801) (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801) := by simp only [q11EdgeS005G002082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge10 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge9.trans hBridge8
  have hInt11 : (3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21606267646724814087924339844371556334143547996157763738777787638066571551603161499682758158854404767801 : Int) * (464425385563040822361 : Int) * (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 : Int) = (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161 : Int) * 3704166273552191672365927820219513153501142070125665329595954996761913016680637919308464417997331346602933059861151801 * 326390939687576762627161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P02LogP5 * (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161) (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161 : Int) * 1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 = (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161 : Int) * 1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P02LogP5 * (q11EdgeS005G002082P02LogY ^ 2)) = q11EdgeS005G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02LogY ^ 2) 5 q11EdgeS005G002082P02LogP5 q11EdgeS005G002082P02LogP6 q11EdgeS005G002082P02LogP5_exact hBridge19
def q11EdgeS005G002082P02LogPositive : QI := ⟨((422556606413 : Rat) / 549755813888), ((211278303207 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P02LogPositive_exact : logPos q11EdgeS005G002082P02LogArgument q11EdgeS005G002082P02LogK = q11EdgeS005G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P02LogArgument q11EdgeS005G002082P02LogK q11EdgeS005G002082P02LogDown q11EdgeS005G002082P02LogUp q11EdgeS005G002082P02LogY q11EdgeS005G002082P02LogH0 q11EdgeS005G002082P02LogP6 q11EdgeS005G002082P02LogPositive
    q11EdgeS005G002082P02LogDown_exact q11EdgeS005G002082P02LogUp_exact q11EdgeS005G002082P02LogY_exact q11EdgeS005G002082P02LogH0_exact q11EdgeS005G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02LogDown = N3.frac (296428437925) (274877906944) := by simp only [q11EdgeS005G002082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P02LogUp = N3.frac (1185713751701) (1099511627776) := by simp only [q11EdgeS005G002082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P02LogY = N3.frac (21550530981) (571306344869) := by simp only [q11EdgeS005G002082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P02LogH0 = N3.frac (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716) (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055) := by simp only [q11EdgeS005G002082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P02LogP6 = N3.frac (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161) (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961) := by simp only [q11EdgeS005G002082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (296428437925 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (571306344869 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 571306344869 ≤ (21550530981 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21550530981 : Int) * (203825857133409823585422544503563130309062292563570702359376908823712432197062250381156678366492946813981711344642249716 : Int) * (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) = (4392555448882428253347393045299888504614787040950116333179681869461427037497651924024696055752158722632698114300111970866196451396 : Int) * 571306344869 * 203729145045370541980126030112073223442562813856911593127777524821905215917435085561965542989853224063161318292363349055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0) = N3.frac (4392555448882428253347393045299888504614787040950116333179681869461427037497651924024696055752158722632698114300111970866196451396) (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4392555448882428253347393045299888504614787040950116333179681869461427037497651924024696055752158722632698114300111970866196451396 : Int) * (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) = (8785110897764856506694786090599777009229574081900232666359363738922854074995303848049392111504317445265396228600223941732392902792 : Int) * 1 * 116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) = N3.frac (8785110897764856506694786090599777009229574081900232666359363738922854074995303848049392111504317445265396228600223941732392902792) (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (690712976337406679448529202580468004761706041237355061722331742417985640326615096813115093272741291097983066055686089705175768368623705020909928714173109 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21550530981 : Int) * (10034499182408426475801492935422858599056805758995169711499854417033499685260567921185834134496722287605881362514834293598161 : Int) * (690712976337406679448529202580468004761706041237355061722331742417985640326615096813115093272741291097983066055686089705175768368623705020909928714173109 : Int) = (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 571306344869 * 1209006310783729360053226345223665695479027538798134071668479904256194647696721442261219070145214279542101246356193283618856164677628186666961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) = N3.frac (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941) (690712976337406679448529202580468004761706041237355061722331742417985640326615096813115093272741291097983066055686089705175768368623705020909928714173109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (571306344869 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21550530981 : Int) * (21550530981 : Int) * (326390939687576762627161 : Int) = (464425385563040822361 : Int) * 571306344869 * 571306344869 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) = N3.frac (464425385563040822361) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082P02LogY ^ 2) = (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogY) := pow_two q11EdgeS005G002082P02LogY
  have hBridge38 : (q11EdgeS005G002082P02LogY ^ 2) = N3.frac (464425385563040822361) (326390939687576762627161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 326390939687576762627161 - (464425385563040822361 : Int) * 1) * (326390939687576762627161 : Int) = (325926514302013721804800 : Int) * 1 * 326390939687576762627161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2)) = N3.frac (325926514302013721804800) (326390939687576762627161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (690712976337406679448529202580468004761706041237355061722331742417985640326615096813115093272741291097983066055686089705175768368623705020909928714173109 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (326390939687576762627161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (689730152976390738119302548706522032162072011700460209997688382839838856958956317846305490103975696647207155174210505773716514080636725166428852007731200 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (325926514302013721804800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 326390939687576762627161 * (689730152976390738119302548706522032162072011700460209997688382839838856958956317846305490103975696647207155174210505773716514080636725166428852007731200 : Int) = (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 690712976337406679448529202580468004761706041237355061722331742417985640326615096813115093272741291097983066055686089705175768368623705020909928714173109 * (325926514302013721804800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))) = N3.frac (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941) (689730152976390738119302548706522032162072011700460209997688382839838856958956317846305490103975696647207155174210505773716514080636725166428852007731200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (689730152976390738119302548706522032162072011700460209997688382839838856958956317846305490103975696647207155174210505773716514080636725166428852007731200 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * (344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 : Int) = (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 1 * 689730152976390738119302548706522032162072011700460209997688382839838856958956317846305490103975696647207155174210505773716514080636725166428852007731200 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2)))) = N3.frac (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941) (344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G002082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G002082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1185713751701 : Int) * 274877906944 - (296428437925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1185713751700 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (296428437925 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1185713751700 : Int) = (1 : Int) * 1099511627776 * (296428437925 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) / q11EdgeS005G002082P02LogDown) = N3.frac (1) (1185713751700) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8785110897764856506694786090599777009229574081900232666359363738922854074995303848049392111504317445265396228600223941732392902792 : Int) * 344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 - (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795) * (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) = (286330057266513408785175503359966761906030729406374475428208724643767348679114467274026760392615953642964366304702612121627783026317768541090697173514809 : Int) * 116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 * 344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) = N3.frac (286330057266513408785175503359966761906030729406374475428208724643767348679114467274026760392615953642964366304702612121627783026317768541090697173514809) (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((286330057266513408785175503359966761906030729406374475428208724643767348679114467274026760392615953642964366304702612121627783026317768541090697173514809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) * (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Int) = (55614373533663195938869410827858167317161352844476407639098417777124909863405146576378187877983178817494280858165262155561924558515633634217747975953803731922270136469 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogK : Rat) * L2.lo)) = N3.frac (55614373533663195938869410827858167317161352844476407639098417777124909863405146576378187877983178817494280858165262155561924558515633634217747975953803731922270136469) (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8785110897764856506694786090599777009229574081900232666359363738922854074995303848049392111504317445265396228600223941732392902792 : Int) * 344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 + (216248785509311964962220720310882946574555949888124624297030444591270129082061618043170084773798934502003738620686428516268418595125941 : Int) * 116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795) * (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) = (286330057266513413542648784564829991074886576245799300068439622182509083213784248281969600197971550592706231328279171165710032681419195898995906266285511 : Int) * 116391753199156985508391323903291983712657286346531786642702276979410589090556077221984809172855931394319969546717613664271655248795 * 344865076488195369059651274353261016081036005850230104998844191419919428479478158923152745051987848323603577587105252886858257040318362583214426003865600 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) = N3.frac (286330057266513413542648784564829991074886576245799300068439622182509083213784248281969600197971550592706231328279171165710032681419195898995906266285511) (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1185713751700 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((286330057266513413542648784564829991074886576245799300068439622182509083213784248281969600197971550592706231328279171165710032681419195898995906266285511 : Int) * 1185713751700 + (1 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) * (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) = (286330057269712765693141473381012305761189181921222197387572174801100161080608582013169809696355392433386020360331804441632388488364536589897418384098759 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 * 1185713751700 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) / q11EdgeS005G002082P02LogDown)) = N3.frac (286330057269712765693141473381012305761189181921222197387572174801100161080608582013169809696355392433386020360331804441632388488364536589897418384098759) (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((286330057269712765693141473381012305761189181921222197387572174801100161080608582013169809696355392433386020360331804441632388488364536589897418384098759 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600) * (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Int) = (55614373533724218829184647603493232260757517863182416419315680926799999576625388139121606819805492098335656862407225707113061430149257250065567533869061223766740326251 : Int) * 3793515841370149059656164017885871176891396064352531154987286105619113713274259748154680195571866331559639353458157781755440827443501988415358686042521600 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) / q11EdgeS005G002082P02LogDown)) + ((q11EdgeS005G002082P02LogK : Rat) * L2.hi)) = N3.frac (55614373533724218829184647603493232260757517863182416419315680926799999576625388139121606819805492098335656862407225707113061430149257250065567533869061223766740326251) (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (845113212826 : Int) * 72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 ≤ (55614373533663195938869410827858167317161352844476407639098417777124909863405146576378187877983178817494280858165262155561924558515633634217747975953803731922270136469 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (55614373533663195938869410827858167317161352844476407639098417777124909863405146576378187877983178817494280858165262155561924558515633634217747975953803731922270136469 : Int) * 1099511627776 < ((845113212826 : Int)+1) * 72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogK : Rat) * L2.lo))) = N3.frac (845113212826) 1099511627776 := root129_rdn_cert (845113212826 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((845113212828 : Int)-1) * 72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 < (55614373533724218829184647603493232260757517863182416419315680926799999576625388139121606819805492098335656862407225707113061430149257250065567533869061223766740326251 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (55614373533724218829184647603493232260757517863182416419315680926799999576625388139121606819805492098335656862407225707113061430149257250065567533869061223766740326251 : Int) * 1099511627776 ≤ (845113212828 : Int) * 72355572535899144356845169408528731859043046271372435664888116943723940148816294634908298407971693640892779416239886889561478184576072471911596032000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) / q11EdgeS005G002082P02LogDown)) + ((q11EdgeS005G002082P02LogK : Rat) * L2.hi))) = N3.frac (845113212828) 1099511627776 := root129_rup_cert (845113212828 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082P02LogPositive.lo = N3.frac (422556606413) (549755813888) := by simp only [q11EdgeS005G002082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082P02LogPositive.hi = N3.frac (211278303207) (274877906944) := by simp only [q11EdgeS005G002082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (845113212826 : Int) * 549755813888 = (422556606413 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogK : Rat) * L2.lo))) = q11EdgeS005G002082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (845113212828 : Int) * 274877906944 = (211278303207 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P02LogY * q11EdgeS005G002082P02LogP6) / ((1 : Rat) - (q11EdgeS005G002082P02LogY ^ 2))))) + ((q11EdgeS005G002082P02LogUp - q11EdgeS005G002082P02LogDown) / q11EdgeS005G002082P02LogDown)) + ((q11EdgeS005G002082P02LogK : Rat) * L2.hi))) = q11EdgeS005G002082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082P02LogValue : QI := ⟨((422556606413 : Rat) / 549755813888), ((211278303207 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P02LogValue_exact : logI q11EdgeS005G002082P02LogArgument = q11EdgeS005G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P02LogArgument q11EdgeS005G002082P02LogK q11EdgeS005G002082P02LogPositive q11EdgeS005G002082P02LogValue q11EdgeS005G002082P02LogK_exact q11EdgeS005G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02LogArgument = N3.frac (525065848297511480638669028541015774754441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (525065848297511480638669028541015774754441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P02LogPositive.lo = N3.frac (422556606413) (549755813888) := by simp only [q11EdgeS005G002082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P02LogPositive.hi = N3.frac (211278303207) (274877906944) := by simp only [q11EdgeS005G002082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P02LogValue.lo = N3.frac (422556606413) (549755813888) := by simp only [q11EdgeS005G002082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P02LogValue.hi = N3.frac (211278303207) (274877906944) := by simp only [q11EdgeS005G002082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (422556606413 : Int) * 549755813888 = (422556606413 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P02LogPositive.lo = q11EdgeS005G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (211278303207 : Int) * 274877906944 = (211278303207 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P02LogPositive.hi = q11EdgeS005G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P02AtanMagnitude : Rat := ((478126805093472519229 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P02AtanReduced : Rat := ((478126805093472519229 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P02AtanRatio : Rat := ((279061335461390076916 : Rat) / 3612308261830417557687)
def q11EdgeS005G002082P02AtanDown : Rat := ((84940475995 : Rat) / 1099511627776)
def q11EdgeS005G002082P02AtanUp : Rat := ((21235118999 : Rat) / 274877906944)
def q11EdgeS005G002082P02AtanIndex : Nat := 3
theorem q11EdgeS005G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P02AtanArgument = q11EdgeS005G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P02AtanArgument = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (478126805093472519229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P02AtanMagnitude = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478126805093472519229 : Int) * 544481961637500000000 = (478126805093472519229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P02AtanArgument = q11EdgeS005G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P02AtanMagnitude = q11EdgeS005G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P02AtanMagnitude = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (478126805093472519229 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P02AtanReduced = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478126805093472519229 : Int) * 544481961637500000000 = (478126805093472519229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P02AtanMagnitude = q11EdgeS005G002082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P02AtanIndex_exact : atIdx q11EdgeS005G002082P02AtanReduced = q11EdgeS005G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P02AtanReduced = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 544481961637500000000 ≤ (478126805093472519229 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 544481961637500000000 ≤ (478126805093472519229 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 544481961637500000000 ≤ (478126805093472519229 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082P02AtanIndex]
theorem q11EdgeS005G002082P02AtanRatio_exact : (q11EdgeS005G002082P02AtanReduced - (q11EdgeS005G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P02AtanReduced * ((q11EdgeS005G002082P02AtanIndex : Rat) / 4)) = q11EdgeS005G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P02AtanReduced = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((478126805093472519229 : Int) * 4 - (3 : Int) * 544481961637500000000) * (544481961637500000000 : Int) = (69765333865347519229 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P02AtanReduced - ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (69765333865347519229) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (478126805093472519229 : Int) * (3 : Int) * (725975948850000000000 : Int) = (478126805093472519229 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P02AtanReduced * ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (478126805093472519229) (725975948850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 725975948850000000000 + (478126805093472519229 : Int) * 1) * (725975948850000000000 : Int) = (1204102753943472519229 : Int) * 1 * 725975948850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P02AtanReduced * ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1204102753943472519229) (725975948850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3612308261830417557687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1204102753943472519229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (69765333865347519229 : Int) * 725975948850000000000 * (3612308261830417557687 : Int) = (279061335461390076916 : Int) * 544481961637500000000 * (1204102753943472519229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P02AtanReduced - ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P02AtanReduced * ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (279061335461390076916) (3612308261830417557687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P02AtanRatio = N3.frac (279061335461390076916) (3612308261830417557687) := by simp only [q11EdgeS005G002082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3612308261830417557687 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3612308261830417557687 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (279061335461390076916 : Int) * 3612308261830417557687 = (279061335461390076916 : Int) * 3612308261830417557687 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P02AtanReduced - ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P02AtanReduced * ((q11EdgeS005G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P02AtanDown_exact : rdn q11EdgeS005G002082P02AtanRatio = q11EdgeS005G002082P02AtanDown := by
  have hBridge1 : q11EdgeS005G002082P02AtanRatio = N3.frac (279061335461390076916) (3612308261830417557687) := by simp only [q11EdgeS005G002082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3612308261830417557687 : Nat) := by decide +kernel
  have hInt3 : (84940475995 : Int) * 3612308261830417557687 ≤ (279061335461390076916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (279061335461390076916 : Int) * 1099511627776 < ((84940475995 : Int)+1) * 3612308261830417557687 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P02AtanRatio) = N3.frac (84940475995) 1099511627776 := root129_rdn_cert (84940475995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84940475995 : Int) * 1099511627776 = (84940475995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P02AtanRatio) = q11EdgeS005G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P02AtanUp_exact : rup q11EdgeS005G002082P02AtanRatio = q11EdgeS005G002082P02AtanUp := by
  have hBridge1 : q11EdgeS005G002082P02AtanRatio = N3.frac (279061335461390076916) (3612308261830417557687) := by simp only [q11EdgeS005G002082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3612308261830417557687 : Nat) := by decide +kernel
  have hInt3 : ((84940475996 : Int)-1) * 3612308261830417557687 < (279061335461390076916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (279061335461390076916 : Int) * 1099511627776 ≤ (84940475996 : Int) * 3612308261830417557687 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P02AtanRatio) = N3.frac (84940475996) 1099511627776 := root129_rup_cert (84940475996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P02AtanUp = N3.frac (21235118999) (274877906944) := by simp only [q11EdgeS005G002082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84940475996 : Int) * 274877906944 = (21235118999 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P02AtanRatio) = q11EdgeS005G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P02AtanH0 : Rat := ((1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G002082P02AtanH1 : Rat := ((491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G002082P02AtanH2 : Rat := ((1219229565775621239703294281780870908272103857676901728598303527938661054893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G002082P02AtanH3 : Rat := ((144020327504280172265507708056459713886880693925199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G002082P02AtanH4 : Rat := ((13233250055600606380607711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P02AtanP1 : Rat := ((7214884462257171240025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082P02AtanP2 : Rat := ((52054557803719951011525427029795996162000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082P02AtanP3 : Rat := ((375567620287726855531791686754656190875100233102550591516075015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082P02AtanP4 : Rat := ((2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082P02AtanP5 : Rat := ((19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082P02AtanP6 : Rat := ((141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082P02AtanH6_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 6 0 = q11EdgeS005G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P02AtanH5_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 5 1 = q11EdgeS005G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7214884462257171240025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH6)) = q11EdgeS005G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 5 0 q11EdgeS005G002082P02AtanH6 q11EdgeS005G002082P02AtanH5 q11EdgeS005G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a7d8c6459e71c29 : q11EdgeS005G002082P02AtanH4 = N3.frac (13233250055600606380607711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanH4_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 4 2 = q11EdgeS005G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH4 = N3.frac (13233250055600606380607711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a7d8c6459e71c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7214884462257171240025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7214884462257171240025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH5) = N3.frac (-7214884462257171240025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7214884462257171240025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233250055600606380607711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH5)) = N3.frac (13233250055600606380607711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233250055600606380607711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233250055600606380607711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH5)) = q11EdgeS005G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 4 1 q11EdgeS005G002082P02AtanH5 q11EdgeS005G002082P02AtanH4 q11EdgeS005G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6f20831cc7b8956 : q11EdgeS005G002082P02AtanH3 = N3.frac (144020327504280172265507708056459713886880693925199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanH3_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 3 3 = q11EdgeS005G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH3 = N3.frac (144020327504280172265507708056459713886880693925199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6f20831cc7b8956
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH4 = N3.frac (13233250055600606380607711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a7d8c6459e71c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7214884462257171240025 : Int) * (13233250055600606380607711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-95476370211316662379584340350329294150946832775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH4) = N3.frac (-95476370211316662379584340350329294150946832775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-95476370211316662379584340350329294150946832775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144020327504280172265507708056459713886880693925199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH4)) = N3.frac (144020327504280172265507708056459713886880693925199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144020327504280172265507708056459713886880693925199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144020327504280172265507708056459713886880693925199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH4)) = q11EdgeS005G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 3 2 q11EdgeS005G002082P02AtanH4 q11EdgeS005G002082P02AtanH3 q11EdgeS005G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fb897e67732742f : q11EdgeS005G002082P02AtanH2 = N3.frac (1219229565775621239703294281780870908272103857676901728598303527938661054893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanH2_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 2 4 = q11EdgeS005G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH2 = N3.frac (1219229565775621239703294281780870908272103857676901728598303527938661054893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb897e67732742f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH3 = N3.frac (144020327504280172265507708056459713886880693925199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6f20831cc7b8956
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7214884462257171240025 : Int) * (144020327504280172265507708056459713886880693925199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1039090023159820139586177246794324639268496571580441875993913911424889975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH3) = N3.frac (-1039090023159820139586177246794324639268496571580441875993913911424889975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1039090023159820139586177246794324639268496571580441875993913911424889975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219229565775621239703294281780870908272103857676901728598303527938661054893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH3)) = N3.frac (1219229565775621239703294281780870908272103857676901728598303527938661054893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219229565775621239703294281780870908272103857676901728598303527938661054893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219229565775621239703294281780870908272103857676901728598303527938661054893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH3)) = q11EdgeS005G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 2 3 q11EdgeS005G002082P02AtanH3 q11EdgeS005G002082P02AtanH2 q11EdgeS005G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2aadb0b441ae89f2 : q11EdgeS005G002082P02AtanH1 = N3.frac (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanH1_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 1 5 = q11EdgeS005G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH1 = N3.frac (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aadb0b441ae89f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH2 = N3.frac (1219229565775621239703294281780870908272103857676901728598303527938661054893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb897e67732742f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7214884462257171240025 : Int) * (1219229565775621239703294281780870908272103857676901728598303527938661054893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1759320090007817488007626843792695831688661545521624535431839219325624051484670493638201480738465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH2) = N3.frac (-1759320090007817488007626843792695831688661545521624535431839219325624051484670493638201480738465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1759320090007817488007626843792695831688661545521624535431839219325624051484670493638201480738465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH2)) = N3.frac (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH2)) = q11EdgeS005G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 1 4 q11EdgeS005G002082P02AtanH2 q11EdgeS005G002082P02AtanH1 q11EdgeS005G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bb0c3695b6977fb : q11EdgeS005G002082P02AtanH0 = N3.frac (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanH0_exact : hsum (-q11EdgeS005G002082P02AtanDown ^ 2) 0 6 = q11EdgeS005G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge8 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (-7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P02AtanH0 = N3.frac (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bb0c3695b6977fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P02AtanH1 = N3.frac (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aadb0b441ae89f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7214884462257171240025 : Int) * (491653685207722411545242387281373842641536083118865165322334772187607132603843296561666040601610591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3547224534216674857354669682303243920413993921604363836423634393455397912175505410074887328827168859721985234699643104775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH1) = N3.frac (-3547224534216674857354669682303243920413993921604363836423634393455397912175505410074887328827168859721985234699643104775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3547224534216674857354669682303243920413993921604363836423634393455397912175505410074887328827168859721985234699643104775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH1)) = N3.frac (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P02AtanDown ^ 2)) * q11EdgeS005G002082P02AtanH1)) = q11EdgeS005G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P02AtanDown ^ 2) 0 5 q11EdgeS005G002082P02AtanH1 q11EdgeS005G002082P02AtanH0 q11EdgeS005G002082P02AtanH1_exact hBridge33
theorem q11EdgeS005G002082P02AtanP0_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8702d7daf0a1b5da : q11EdgeS005G002082P02AtanP1 = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP1_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP1 = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8702d7daf0a1b5da
  have hBridge2 : q11EdgeS005G002082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP0 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7214884462257171240025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7214884462257171240025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP0 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 0 q11EdgeS005G002082P02AtanP0 q11EdgeS005G002082P02AtanP1 q11EdgeS005G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_375221b4c88435a2 : q11EdgeS005G002082P02AtanP2 = N3.frac (52054557803719951011525427029795996162000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP2_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP2 = N3.frac (52054557803719951011525427029795996162000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_375221b4c88435a2
  have hBridge2 : q11EdgeS005G002082P02AtanP1 = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8702d7daf0a1b5da
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7214884462257171240025 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52054557803719951011525427029795996162000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP1 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (52054557803719951011525427029795996162000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52054557803719951011525427029795996162000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52054557803719951011525427029795996162000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP1 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 1 q11EdgeS005G002082P02AtanP1 q11EdgeS005G002082P02AtanP2 q11EdgeS005G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e7c8ea18f1a990f : q11EdgeS005G002082P02AtanP3 = N3.frac (375567620287726855531791686754656190875100233102550591516075015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP3_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP3 = N3.frac (375567620287726855531791686754656190875100233102550591516075015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e7c8ea18f1a990f
  have hBridge2 : q11EdgeS005G002082P02AtanP2 = N3.frac (52054557803719951011525427029795996162000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_375221b4c88435a2
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52054557803719951011525427029795996162000625 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (375567620287726855531791686754656190875100233102550591516075015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP2 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (375567620287726855531791686754656190875100233102550591516075015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375567620287726855531791686754656190875100233102550591516075015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (375567620287726855531791686754656190875100233102550591516075015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP2 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 2 q11EdgeS005G002082P02AtanP2 q11EdgeS005G002082P02AtanP3 q11EdgeS005G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_691f47cca8820762 : q11EdgeS005G002082P02AtanP4 = N3.frac (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP4_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP4 = N3.frac (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_691f47cca8820762
  have hBridge2 : q11EdgeS005G002082P02AtanP3 = N3.frac (375567620287726855531791686754656190875100233102550591516075015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e7c8ea18f1a990f
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (375567620287726855531791686754656190875100233102550591516075015625 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP3 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP3 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 3 q11EdgeS005G002082P02AtanP3 q11EdgeS005G002082P02AtanP4 q11EdgeS005G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa1830a585dc9142 : q11EdgeS005G002082P02AtanP5 = N3.frac (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP5_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP5 = N3.frac (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1830a585dc9142
  have hBridge2 : q11EdgeS005G002082P02AtanP4 = N3.frac (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_691f47cca8820762
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2709676988140821649899075650512545056589548155054062932141388142069705975239202500390625 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP4 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP4 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 4 q11EdgeS005G002082P02AtanP4 q11EdgeS005G002082P02AtanP5 q11EdgeS005G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b6bac548ed298b9 : q11EdgeS005G002082P02AtanP6 = N3.frac (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanP6_exact : (q11EdgeS005G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P02AtanP6 = N3.frac (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b6bac548ed298b9
  have hBridge2 : q11EdgeS005G002082P02AtanP5 = N3.frac (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1830a585dc9142
  have hBridge3 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84940475995 : Int) * (84940475995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7214884462257171240025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P02AtanDown ^ 2) = (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanDown) := pow_two q11EdgeS005G002082P02AtanDown
  have hBridge10 : (q11EdgeS005G002082P02AtanDown ^ 2) = N3.frac (7214884462257171240025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19550006399473023380877427102072415366006436434522143315566766028502958378782776008979286895986287578134765625 : Int) * (7214884462257171240025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P02AtanP5 * (q11EdgeS005G002082P02AtanDown ^ 2)) = N3.frac (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P02AtanP5 * (q11EdgeS005G002082P02AtanDown ^ 2)) = q11EdgeS005G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P02AtanDown ^ 2) 5 q11EdgeS005G002082P02AtanP5 q11EdgeS005G002082P02AtanP6 q11EdgeS005G002082P02AtanP5_exact hBridge19
def q11EdgeS005G002082P02AtanSeries : QI := ⟨((2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705 : Rat) / (9009 * 2 ^ 520)), ((2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G002082P02AtanShifted : QI := ⟨((10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G002082P02AtanPositive : QI := ⟨((10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G002082P02AtanValue : QI := ⟨((99038631853 : Rat) / 137438953472), ((396154527413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7468947ad8827c47 : q11EdgeS005G002082P02AtanSeries.lo = N3.frac (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93a06dfc0792d7ca : q11EdgeS005G002082P02AtanSeries.hi = N3.frac (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanSeries_exact : atser q11EdgeS005G002082P02AtanRatio = q11EdgeS005G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P02AtanRatio q11EdgeS005G002082P02AtanDown q11EdgeS005G002082P02AtanUp q11EdgeS005G002082P02AtanH0 q11EdgeS005G002082P02AtanP6 q11EdgeS005G002082P02AtanSeries
    q11EdgeS005G002082P02AtanDown_exact q11EdgeS005G002082P02AtanUp_exact q11EdgeS005G002082P02AtanH0_exact q11EdgeS005G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02AtanDown = N3.frac (84940475995) (1099511627776) := by simp only [q11EdgeS005G002082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P02AtanUp = N3.frac (21235118999) (274877906944) := by simp only [q11EdgeS005G002082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P02AtanH0 = N3.frac (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bb0c3695b6977fb
  have hBridge7 : q11EdgeS005G002082P02AtanP6 = N3.frac (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b6bac548ed298b9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84940475995 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (84940475995 : Int) * (1785951940980010977774197316515783984990072120509047530555223299689213404145495442468269342494308348325358912942414369804793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (151699607971036279232465685693902366615654661265417498949439973709116322115252689118357935635332231685058247194544442595747072652444035 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) = N3.frac (151699607971036279232465685693902366615654661265417498949439973709116322115252689118357935635332231685058247194544442595747072652444035) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84940475995 : Int) * (141051037408586180767104419654676023423381386530447231692417222257420513633341711401063559662032700158129158221689390502343994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) = N3.frac (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat)) = N3.frac (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((151699607971036279232465685693902366615654661265417498949439973709116322115252689118357935635332231685058247194544442595747072652444035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) - ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat))) = N3.frac (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((151699607971036279232465685693902366615654661265417498949439973709116322115252689118357935635332231685058247194544442595747072652444035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11980942257073861494336963643336414957095784384319269420183968290681006848893431868894257106942138880686602468038964562310531025534178466796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2384116447720846873797010733889780400545578951197205377615430687589622259762834001207588674700523609258167729390987104123495246191148698063707704364639805416455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) + ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat))) = N3.frac (2384116447720846873797010733889780400545578951197205377615430687589622259762834001207588674700523609258167729390987104123495246191148698063707704364639805416455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((21235118999 : Int) * 1099511627776 - (84940475995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P02AtanUp - q11EdgeS005G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2384116447720846873797010733889780400545578951197205377615430687589622259762834001207588674700523609258167729390987104123495246191148698063707704364639805416455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) + ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P02AtanUp - q11EdgeS005G002082P02AtanDown)) = N3.frac (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P02AtanSeries.lo = N3.frac (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7468947ad8827c47
  have hBridge52 : q11EdgeS005G002082P02AtanSeries.hi = N3.frac (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a06dfc0792d7ca
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) - ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat))) = q11EdgeS005G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanH0) + ((q11EdgeS005G002082P02AtanDown * q11EdgeS005G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P02AtanUp - q11EdgeS005G002082P02AtanDown)) = q11EdgeS005G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2aac23a993a46607 : q11EdgeS005G002082P02AtanShifted.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2015839d5767dcb1 : q11EdgeS005G002082P02AtanShifted.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanShifted_exact : atanS q11EdgeS005G002082P02AtanReduced = q11EdgeS005G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P02AtanReduced q11EdgeS005G002082P02AtanRatio q11EdgeS005G002082P02AtanIndex q11EdgeS005G002082P02AtanSeries q11EdgeS005G002082P02AtanShifted
    q11EdgeS005G002082P02AtanIndex_exact q11EdgeS005G002082P02AtanRatio_exact q11EdgeS005G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P02AtanSeries.lo = N3.frac (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7468947ad8827c47
  have hBridge9 : q11EdgeS005G002082P02AtanSeries.hi = N3.frac (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a06dfc0792d7ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2384116447720830268211042429517749249513969286926074842858274021082205884782783117332096108403953321817817507586498472492474544186265335667706313993284824947705 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082P02AtanSeries.lo) = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2384116447748970706486807507902297209988785586445694498282699412687712404812098975202615943172187446940666728559165984945967998456813788876602412526964173612039 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082P02AtanSeries.hi) = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P02AtanShifted.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2aac23a993a46607
  have hBridge21 : q11EdgeS005G002082P02AtanShifted.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2015839d5767dcb1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082P02AtanSeries.lo) = q11EdgeS005G002082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082P02AtanSeries.hi) = q11EdgeS005G002082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85491a891fb35ae0 : q11EdgeS005G002082P02AtanPositive.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddd20abd173e4c41 : q11EdgeS005G002082P02AtanPositive.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P02AtanPositive_exact : atanP q11EdgeS005G002082P02AtanMagnitude = q11EdgeS005G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P02AtanMagnitude q11EdgeS005G002082P02AtanReduced q11EdgeS005G002082P02AtanShifted q11EdgeS005G002082P02AtanPositive
    q11EdgeS005G002082P02AtanReduced_exact q11EdgeS005G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02AtanMagnitude = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (478126805093472519229 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P02AtanShifted.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2aac23a993a46607
  have hBridge10 : q11EdgeS005G002082P02AtanShifted.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2015839d5767dcb1
  have hBridge11 : q11EdgeS005G002082P02AtanPositive.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85491a891fb35ae0
  have hBridge12 : q11EdgeS005G002082P02AtanPositive.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd20abd173e4c41
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P02AtanShifted.lo = q11EdgeS005G002082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P02AtanShifted.hi = q11EdgeS005G002082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P02AtanValue_exact : atanI q11EdgeS005G002082P02AtanArgument = q11EdgeS005G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P02AtanArgument q11EdgeS005G002082P02AtanMagnitude q11EdgeS005G002082P02AtanPositive q11EdgeS005G002082P02AtanValue
    q11EdgeS005G002082P02AtanMagnitude_exact q11EdgeS005G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02AtanArgument = N3.frac (478126805093472519229) (544481961637500000000) := by simp only [q11EdgeS005G002082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (478126805093472519229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P02AtanPositive.lo = N3.frac (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85491a891fb35ae0
  have hBridge10 : q11EdgeS005G002082P02AtanPositive.hi = N3.frac (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddd20abd173e4c41
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (792309054824 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13897264113444516524522306981978487753394747048216191463586420689204710137101328210793297797997198384152612168624693987344414926834935615163891486298284767351779390051355459584 rfl
  have hInt13 : (10625251434568263308624330450941223892120109873592038880119955031555744054226155007719233435953126464188966467356798603577227359047851378684422714047226773627626486791406732109 : Int) * 1099511627776 < ((792309054824 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 847723879823654528952106007381432627765117048184793880641065278384324548803528321678392332884836891733556900027900352516604205276005137844826866228059424648220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P02AtanPositive.lo) = N3.frac (792309054824) 1099511627776 := root129_rdn_cert (792309054824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((792309054826 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13905970239112952637141637579135111981074437081599186368939523873787510723879592714997314349005230490028328962014730793639659128375705877738430744657595852657545094519718936575 rfl
  have hInt17 : (10625251434581681715257081705711791925307953325887858063074559925676438233401500055919087864262495011060931537544380159180440042489591118452414883679482362295680943364147920051 : Int) * 1099511627776 ≤ (792309054826 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 839017754155218416332775410224808400085427014801798975287962093801523962025263817474375781876804785857840106637863546221360003735234875270287607868748339342454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G002082P02AtanPositive.hi) = N3.frac (792309054826) 1099511627776 := root129_rup_cert (792309054826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P02AtanValue.lo = N3.frac (99038631853) (137438953472) := by simp only [q11EdgeS005G002082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P02AtanValue.hi = N3.frac (396154527413) (549755813888) := by simp only [q11EdgeS005G002082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (792309054824 : Int) * 137438953472 = (99038631853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P02AtanPositive.lo) = q11EdgeS005G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (792309054826 : Int) * 549755813888 = (396154527413 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P02AtanPositive.hi) = q11EdgeS005G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P02 : EV := ⟨⟨((218335975345 : Rat) / 1099511627776), ((218335975349 : Rat) / 1099511627776)⟩, ⟨((422556606413 : Rat) / 1099511627776), ((211278303207 : Rat) / 549755813888)⟩, ⟨((99038631853 : Rat) / 137438953472), ((396154527413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G002082P02AtU_exact : edge q11EdgeS005G002082P02U q11EdgeS005G002082Y = q11EdgeS005G002082P02 := by
  refine q11Edge082_exact q11EdgeS005G002082P02U q11EdgeS005G002082Y q11EdgeS005G002082P02LogArgument q11EdgeS005G002082P02AtanArgument q11EdgeS005G002082P02LogValue q11EdgeS005G002082P02AtanValue q11EdgeS005G002082P02
    q11EdgeS005G002082P02LogArgument_exact q11EdgeS005G002082P02AtanArgument_exact q11EdgeS005G002082P02LogValue_exact q11EdgeS005G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P02U = N3.frac (478126805093472519229) (493403098902687605000) := by simp only [q11EdgeS005G002082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (478126805093472519229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P02LogValue.lo = N3.frac (422556606413) (549755813888) := by simp only [q11EdgeS005G002082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P02LogValue.hi = N3.frac (211278303207) (274877906944) := by simp only [q11EdgeS005G002082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (422556606413 : Int) * (1099511627776 : Int) = (422556606413 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) = N3.frac (422556606413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (211278303207 : Int) * (549755813888 : Int) = (211278303207 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) = N3.frac (211278303207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P02AtanValue.lo = N3.frac (99038631853) (137438953472) := by simp only [q11EdgeS005G002082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P02AtanValue.hi = N3.frac (396154527413) (549755813888) := by simp only [q11EdgeS005G002082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((422556606413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-676955021363 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-676955021363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (478126805093472519229 : Int) * (-676955021363 : Int) * (542502444424216767994768916480000 : Int) = (-323670341556274626466521123289127 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-323670341556274626466521123289127) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (423830034706419349995913216 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (99038631853 : Int) * (423830034706419349995913216 : Int) = (337029678432597697120546875 : Int) * 98680619780537521 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.lo) = N3.frac (337029678432597697120546875) (423830034706419349995913216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (423830034706419349995913216 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-323670341556274626466521123289127 : Int) * 423830034706419349995913216 + (337029678432597697120546875 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (107727646837450425847778876710873 : Int) * 542502444424216767994768916480000 * 423830034706419349995913216 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.lo)) = N3.frac (107727646837450425847778876710873) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((211278303207 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-338477510681 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-338477510681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (478126805093472519229 : Int) * (-338477510681 : Int) * (271251222212108383997384458240000 : Int) = (-161835170777898249830713825384949 : Int) * 493403098902687605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-161835170777898249830713825384949) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (396154527413 : Int) * (1695320138825677399983652864 : Int) = (1348118713733793800742421875 : Int) * 98680619780537521 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.hi) = N3.frac (1348118713733793800742421875) (1695320138825677399983652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-161835170777898249830713825384949 : Int) * 1695320138825677399983652864 + (1348118713733793800742421875 : Int) * 271251222212108383997384458240000) * (271251222212108383997384458240000 : Int) = (53863823419508758288073674615051 : Int) * 271251222212108383997384458240000 * 1695320138825677399983652864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.hi)) = N3.frac (53863823419508758288073674615051) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt79 : (218335975345 : Int) * 542502444424216767994768916480000 ≤ (107727646837450425847778876710873 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (107727646837450425847778876710873 : Int) * 1099511627776 < ((218335975345 : Int)+1) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.lo))) = N3.frac (218335975345) 1099511627776 := root129_rdn_cert (218335975345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (271251222212108383997384458240000 : Nat) := by decide +kernel
  have hInt83 : ((218335975349 : Int)-1) * 271251222212108383997384458240000 < (53863823419508758288073674615051 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (53863823419508758288073674615051 : Int) * 1099511627776 ≤ (218335975349 : Int) * 271251222212108383997384458240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.hi))) = N3.frac (218335975349) 1099511627776 := root129_rup_cert (218335975349 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P02.g.lo = N3.frac (218335975345) (1099511627776) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (218335975345 : Int) * 1099511627776 = (218335975345 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.lo))) = q11EdgeS005G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P02.g.hi = N3.frac (218335975349) (1099511627776) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (218335975349 : Int) * 1099511627776 = (218335975349 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P02AtanValue.hi))) = q11EdgeS005G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P02.l.lo = N3.frac (422556606413) (1099511627776) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (422556606413 : Int) * 1099511627776 = (422556606413 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.lo) = q11EdgeS005G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P02.l.hi = N3.frac (211278303207) (549755813888) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (211278303207 : Int) * 549755813888 = (211278303207 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P02LogValue.hi) = q11EdgeS005G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P02.a.lo = N3.frac (99038631853) (137438953472) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (99038631853 : Int) * 137438953472 = (99038631853 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P02AtanValue.lo = q11EdgeS005G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P02.a.hi = N3.frac (396154527413) (549755813888) := by simp only [q11EdgeS005G002082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (396154527413 : Int) * 549755813888 = (396154527413 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P02AtanValue.hi = q11EdgeS005G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P02_exact : edge (q11EdgeS005G002082X - pinnedEdge 2) q11EdgeS005G002082Y = q11EdgeS005G002082P02 := by
  rw [q11EdgeS005G002082P02U_exact]
  exact q11EdgeS005G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
