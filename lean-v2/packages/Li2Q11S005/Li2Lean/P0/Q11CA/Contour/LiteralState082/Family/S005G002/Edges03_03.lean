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

def q11EdgeS005G002082P03U : Rat := ((104112854432659142151 : Rat) / 123350774725671901250)
def q11EdgeS005G002082P03LogArgument : Rat := ((29368274367404823739346441819839224906801 : Rat) / 15215413625423457905077843263789751562500)
def q11EdgeS005G002082P03AtanArgument : Rat := ((34704284810886380717 : Rat) / 45373496803125000000)
theorem q11EdgeS005G002082P03U_exact : q11EdgeS005G002082X - pinnedEdge 3 = q11EdgeS005G002082P03U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (20 : Int) * 493403098902687605000) * (123350774725671901250 : Int) = (104112854432659142151 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 3) = N3.frac (104112854432659142151) (123350774725671901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P03U = N3.frac (104112854432659142151) (123350774725671901250) := by simp only [q11EdgeS005G002082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (104112854432659142151 : Int) * 123350774725671901250 = (104112854432659142151 : Int) * 123350774725671901250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 3) = q11EdgeS005G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P03LogArgument_exact : q11EdgeS005G002082P03U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P03LogArgument := by
  have hBridge1 : q11EdgeS005G002082P03U = N3.frac (104112854432659142151) (123350774725671901250) := by simp only [q11EdgeS005G002082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (104112854432659142151 : Int) * (104112854432659142151 : Int) * (15215413625423457905077843263789751562500 : Int) = (10839486458116072384258551194839224906801 : Int) * 123350774725671901250 * 123350774725671901250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03U * q11EdgeS005G002082P03U) = N3.frac (10839486458116072384258551194839224906801) (15215413625423457905077843263789751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03U ^ 2) = (q11EdgeS005G002082P03U * q11EdgeS005G002082P03U) := pow_two q11EdgeS005G002082P03U
  have hBridge8 : (q11EdgeS005G002082P03U ^ 2) = N3.frac (10839486458116072384258551194839224906801) (15215413625423457905077843263789751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((10839486458116072384258551194839224906801 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 15215413625423457905077843263789751562500) * (15215413625423457905077843263789751562500 : Int) = (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P03U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P03LogArgument = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := by simp only [q11EdgeS005G002082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 = (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P03U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P03AtanArgument_exact : q11EdgeS005G002082P03U / q11EdgeS005G002082Y = q11EdgeS005G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P03U = N3.frac (104112854432659142151) (123350774725671901250) := by simp only [q11EdgeS005G002082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (104112854432659142151 : Int) * 98680619780537521 * (45373496803125000000 : Int) = (34704284810886380717 : Int) * 123350774725671901250 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03U / q11EdgeS005G002082Y) = N3.frac (34704284810886380717) (45373496803125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P03AtanArgument = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34704284810886380717 : Int) * 45373496803125000000 = (34704284810886380717 : Int) * 45373496803125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P03U / q11EdgeS005G002082Y) = q11EdgeS005G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P03LogK : Int := 1
def q11EdgeS005G002082P03LogDown : Rat := ((530559995765 : Rat) / 549755813888)
def q11EdgeS005G002082P03LogUp : Rat := ((1061119991531 : Rat) / 1099511627776)
def q11EdgeS005G002082P03LogY : Rat := ((-19195818123 : Rat) / 1080315809653)
theorem q11EdgeS005G002082P03LogK_exact : logRed q11EdgeS005G002082P03LogArgument = q11EdgeS005G002082P03LogK := by
  have hBridge1 : q11EdgeS005G002082P03LogArgument = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := by simp only [q11EdgeS005G002082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (15215413625423457905077843263789751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3199910387885769951974206462657213708201 : Int) * 29368274367404823739346441819839224906801 + (-6176358299291561779477565372706574103894 : Int) * 15215413625423457905077843263789751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P03LogArgument.num = (29368274367404823739346441819839224906801 : Int) ∧ q11EdgeS005G002082P03LogArgument.den = (15215413625423457905077843263789751562500 : Nat) := N3.canonical hInt2 (3199910387885769951974206462657213708201) (-6176358299291561779477565372706574103894) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 29368274367404823739346441819839224906801 := by decide +kernel
  have hInt6 : (29368274367404823739346441819839224906801 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 29368274367404823739346441819839224906801 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 15215413625423457905077843263789751562500 := by decide +kernel
  have hInt9 : (15215413625423457905077843263789751562500 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 15215413625423457905077843263789751562500 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (30430827250846915810155686527579503125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29368274367404823739346441819839224906801 : Int) * 1 * (30430827250846915810155686527579503125000 : Int) = (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P03LogArgument / pow2z (1 : Int)) = N3.frac (29368274367404823739346441819839224906801) (30430827250846915810155686527579503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30430827250846915810155686527579503125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (29368274367404823739346441819839224906801 : Int) * 3 ≤ (4 : Int) * 30430827250846915810155686527579503125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (30430827250846915810155686527579503125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 30430827250846915810155686527579503125000 ≤ (29368274367404823739346441819839224906801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29368274367404823739346441819839224906801 : Int) - (Nat.log2 15215413625423457905077843263789751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P03LogDown_exact : rdn (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK) = q11EdgeS005G002082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogArgument = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := by simp only [q11EdgeS005G002082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30430827250846915810155686527579503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29368274367404823739346441819839224906801 : Int) * 1 * (30430827250846915810155686527579503125000 : Int) = (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK) = N3.frac (29368274367404823739346441819839224906801) (30430827250846915810155686527579503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30430827250846915810155686527579503125000 : Nat) := by decide +kernel
  have hInt17 : (1061119991530 : Int) * 30430827250846915810155686527579503125000 ≤ (29368274367404823739346441819839224906801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29368274367404823739346441819839224906801 : Int) * 1099511627776 < ((1061119991530 : Int)+1) * 30430827250846915810155686527579503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK)) = N3.frac (1061119991530) 1099511627776 := root129_rdn_cert (1061119991530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P03LogDown = N3.frac (530559995765) (549755813888) := by simp only [q11EdgeS005G002082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1061119991530 : Int) * 549755813888 = (530559995765 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK)) = q11EdgeS005G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P03LogUp_exact : rup (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK) = q11EdgeS005G002082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogArgument = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := by simp only [q11EdgeS005G002082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15215413625423457905077843263789751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30430827250846915810155686527579503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29368274367404823739346441819839224906801 : Int) * 1 * (30430827250846915810155686527579503125000 : Int) = (29368274367404823739346441819839224906801 : Int) * 15215413625423457905077843263789751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK) = N3.frac (29368274367404823739346441819839224906801) (30430827250846915810155686527579503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30430827250846915810155686527579503125000 : Nat) := by decide +kernel
  have hInt17 : ((1061119991531 : Int)-1) * 30430827250846915810155686527579503125000 < (29368274367404823739346441819839224906801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29368274367404823739346441819839224906801 : Int) * 1099511627776 ≤ (1061119991531 : Int) * 30430827250846915810155686527579503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK)) = N3.frac (1061119991531) 1099511627776 := root129_rup_cert (1061119991531 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P03LogUp = N3.frac (1061119991531) (1099511627776) := by simp only [q11EdgeS005G002082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1061119991531 : Int) * 1099511627776 = (1061119991531 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P03LogArgument / pow2z q11EdgeS005G002082P03LogK)) = q11EdgeS005G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P03LogY_exact : logCoordinate q11EdgeS005G002082P03LogDown = q11EdgeS005G002082P03LogY := by
  have hBridge1 : q11EdgeS005G002082P03LogDown = N3.frac (530559995765) (549755813888) := by simp only [q11EdgeS005G002082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((530559995765 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-19195818123 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P03LogDown - (1 : Rat)) = N3.frac (-19195818123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((530559995765 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1080315809653 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P03LogDown + (1 : Rat)) = N3.frac (1080315809653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-19195818123 : Int) * 549755813888 * (1080315809653 : Int) = (-19195818123 : Int) * 549755813888 * (1080315809653 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P03LogDown - (1 : Rat)) / (q11EdgeS005G002082P03LogDown + (1 : Rat))) = N3.frac (-19195818123) (1080315809653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P03LogDown = ((q11EdgeS005G002082P03LogDown - (1 : Rat)) / (q11EdgeS005G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P03LogDown = N3.frac (-19195818123) (1080315809653) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-19195818123 : Int) * 1080315809653 = (-19195818123 : Int) * 1080315809653 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P03LogDown = q11EdgeS005G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P03LogH0 : Rat := ((833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268 : Rat) / 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865)
def q11EdgeS005G002082P03LogH1 : Rat := ((714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521 : Rat) / 2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955)
def q11EdgeS005G002082P03LogH2 : Rat := ((122431471796315070821711796280158905399798526120726384671772963517006476128 : Rat) / 612019302902210725258570114434868405587128287157683252619792475067189802665)
def q11EdgeS005G002082P03LogH3 : Rat := ((14986570955837441962747234316264554650716084210311 : Rat) / 104880235072309638833407666766743206489216561160637)
def q11EdgeS005G002082P03LogH4 : Rat := ((12841221049349087864972660 : Rat) / 115541142610035475870060491)
def q11EdgeS005G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P03LogP1 : Rat := ((368479433411295243129 : Rat) / 1167082248586216927980409)
def q11EdgeS005G002082P03LogP2 : Rat := ((135777092847109165136705908734543221710641 : Rat) / 1362080974965060244589709958009652032327487807281)
def q11EdgeS005G002082P03LogP3 : Rat := ((50031066242535613272577331637959901105075124840790041381435689 : Rat) / 1589660527018729156515766530999658196330203343266709747064396039135557929)
def q11EdgeS005G002082P03LogP4 : Rat := ((18435418942012502815213359152994238600422936754303198967480726895103899734332630881 : Rat) / 1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961)
def q11EdgeS005G002082P03LogP5 : Rat := ((6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649 : Rat) / 2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049)
def q11EdgeS005G002082P03LogP6 : Rat := ((2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721 : Rat) / 2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041)
theorem q11EdgeS005G002082P03LogH6_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 6 0 = q11EdgeS005G002082P03LogH6 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P03LogH5_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 5 1 = q11EdgeS005G002082P03LogH5 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1167082248586216927980409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH6)) = q11EdgeS005G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 5 0 q11EdgeS005G002082P03LogH6 q11EdgeS005G002082P03LogH5 q11EdgeS005G002082P03LogH6_exact hBridge32
theorem q11EdgeS005G002082P03LogH4_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 4 2 = q11EdgeS005G002082P03LogH4 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH4 = N3.frac (12841221049349087864972660) (115541142610035475870060491) := by simp only [q11EdgeS005G002082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12837904734448386207784499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (1 : Int) * (12837904734448386207784499 : Int) = (368479433411295243129 : Int) * 1167082248586216927980409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH5) = N3.frac (368479433411295243129) (12837904734448386207784499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12837904734448386207784499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (115541142610035475870060491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12837904734448386207784499 + (368479433411295243129 : Int) * 9) * (115541142610035475870060491 : Int) = (12841221049349087864972660 : Int) * 9 * 12837904734448386207784499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH5)) = N3.frac (12841221049349087864972660) (115541142610035475870060491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115541142610035475870060491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115541142610035475870060491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12841221049349087864972660 : Int) * 115541142610035475870060491 = (12841221049349087864972660 : Int) * 115541142610035475870060491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH5)) = q11EdgeS005G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 4 1 q11EdgeS005G002082P03LogH5 q11EdgeS005G002082P03LogH4 q11EdgeS005G002082P03LogH5_exact hBridge32
theorem q11EdgeS005G002082P03LogH3_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 3 3 = q11EdgeS005G002082P03LogH3 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH3 = N3.frac (14986570955837441962747234316264554650716084210311) (104880235072309638833407666766743206489216561160637) := by simp only [q11EdgeS005G002082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH4 = N3.frac (12841221049349087864972660) (115541142610035475870060491) := by simp only [q11EdgeS005G002082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115541142610035475870060491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14982890724615662690486809538106172355602365880091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (12841221049349087864972660 : Int) * (14982890724615662690486809538106172355602365880091 : Int) = (525747317397038894346396879768899301959761460 : Int) * 1167082248586216927980409 * 115541142610035475870060491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH4) = N3.frac (525747317397038894346396879768899301959761460) (14982890724615662690486809538106172355602365880091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14982890724615662690486809538106172355602365880091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104880235072309638833407666766743206489216561160637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14982890724615662690486809538106172355602365880091 + (525747317397038894346396879768899301959761460 : Int) * 7) * (104880235072309638833407666766743206489216561160637 : Int) = (14986570955837441962747234316264554650716084210311 : Int) * 7 * 14982890724615662690486809538106172355602365880091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH4)) = N3.frac (14986570955837441962747234316264554650716084210311) (104880235072309638833407666766743206489216561160637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104880235072309638833407666766743206489216561160637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104880235072309638833407666766743206489216561160637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14986570955837441962747234316264554650716084210311 : Int) * 104880235072309638833407666766743206489216561160637 = (14986570955837441962747234316264554650716084210311 : Int) * 104880235072309638833407666766743206489216561160637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH4)) = q11EdgeS005G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 3 2 q11EdgeS005G002082P03LogH4 q11EdgeS005G002082P03LogH3 q11EdgeS005G002082P03LogH4_exact hBridge32
theorem q11EdgeS005G002082P03LogH2_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 2 4 = q11EdgeS005G002082P03LogH2 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH2 = N3.frac (122431471796315070821711796280158905399798526120726384671772963517006476128) (612019302902210725258570114434868405587128287157683252619792475067189802665) := by simp only [q11EdgeS005G002082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH3 = N3.frac (14986570955837441962747234316264554650716084210311) (104880235072309638833407666766743206489216561160637) := by simp only [q11EdgeS005G002082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104880235072309638833407666766743206489216561160637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122403860580442145051714022886973681117425657431536650523958495013437960533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (14986570955837441962747234316264554650716084210311 : Int) * (122403860580442145051714022886973681117425657431536650523958495013437960533 : Int) = (5522243174585153999554678637044856474573737837946829562893700713703119 : Int) * 1167082248586216927980409 * 104880235072309638833407666766743206489216561160637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH3) = N3.frac (5522243174585153999554678637044856474573737837946829562893700713703119) (122403860580442145051714022886973681117425657431536650523958495013437960533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122403860580442145051714022886973681117425657431536650523958495013437960533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (612019302902210725258570114434868405587128287157683252619792475067189802665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 122403860580442145051714022886973681117425657431536650523958495013437960533 + (5522243174585153999554678637044856474573737837946829562893700713703119 : Int) * 5) * (612019302902210725258570114434868405587128287157683252619792475067189802665 : Int) = (122431471796315070821711796280158905399798526120726384671772963517006476128 : Int) * 5 * 122403860580442145051714022886973681117425657431536650523958495013437960533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH3)) = N3.frac (122431471796315070821711796280158905399798526120726384671772963517006476128) (612019302902210725258570114434868405587128287157683252619792475067189802665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (612019302902210725258570114434868405587128287157683252619792475067189802665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (612019302902210725258570114434868405587128287157683252619792475067189802665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122431471796315070821711796280158905399798526120726384671772963517006476128 : Int) * 612019302902210725258570114434868405587128287157683252619792475067189802665 = (122431471796315070821711796280158905399798526120726384671772963517006476128 : Int) * 612019302902210725258570114434868405587128287157683252619792475067189802665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH3)) = q11EdgeS005G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 2 3 q11EdgeS005G002082P03LogH3 q11EdgeS005G002082P03LogH2 q11EdgeS005G002082P03LogH3_exact hBridge32
theorem q11EdgeS005G002082P03LogH1_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 1 5 = q11EdgeS005G002082P03LogH1 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH1 = N3.frac (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521) (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955) := by simp only [q11EdgeS005G002082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH2 = N3.frac (122431471796315070821711796280158905399798526120726384671772963517006476128) (612019302902210725258570114434868405587128287157683252619792475067189802665) := by simp only [q11EdgeS005G002082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (612019302902210725258570114434868405587128287157683252619792475067189802665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (122431471796315070821711796280158905399798526120726384671772963517006476128 : Int) * (714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985 : Int) = (45113479359217150744845920202627269674633674014365593520434808291138272074189500949333294524512 : Int) * 1167082248586216927980409 * 612019302902210725258570114434868405587128287157683252619792475067189802665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH2) = N3.frac (45113479359217150744845920202627269674633674014365593520434808291138272074189500949333294524512) (714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985 + (45113479359217150744845920202627269674633674014365593520434808291138272074189500949333294524512 : Int) * 3) * (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 : Int) = (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521 : Int) * 3 * 714276864209281093016527776026837236214877806936029374845080788769016350066274836252161197695989985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH2)) = N3.frac (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521) (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521 : Int) * 2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 = (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521 : Int) * 2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH2)) = q11EdgeS005G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 1 4 q11EdgeS005G002082P03LogH2 q11EdgeS005G002082P03LogH1 q11EdgeS005G002082P03LogH2_exact hBridge32
theorem q11EdgeS005G002082P03LogH0_exact : hsum (q11EdgeS005G002082P03LogY ^ 2) 0 6 = q11EdgeS005G002082P03LogH0 := by
  have hBridge1 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge8 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P03LogH0 = N3.frac (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268) (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865) := by simp only [q11EdgeS005G002082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P03LogH1 = N3.frac (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521) (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955) := by simp only [q11EdgeS005G002082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (368479433411295243129 : Int) * (714412204647358744468762313787445118023901707958072471625642093193889764882497404755009197579563521 : Int) * (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) = (87748734796857685504733914036709879800995070147168961708446319372162692739774440770889569746441855734893789897131432403 : Int) * 1167082248586216927980409 * 2142830592627843279049583328080511708644633420808088124535242366307049050198824508756483593087969955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH1) = N3.frac (87748734796857685504733914036709879800995070147168961708446319372162692739774440770889569746441855734893789897131432403) (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 + (87748734796857685504733914036709879800995070147168961708446319372162692739774440770889569746441855734893789897131432403 : Int) * 1) * (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) = (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268 : Int) * 1 * 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH1)) = N3.frac (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268) (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268 : Int) * 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 = (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268 : Int) * 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P03LogY ^ 2) * q11EdgeS005G002082P03LogH1)) = q11EdgeS005G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 0 5 q11EdgeS005G002082P03LogH1 q11EdgeS005G002082P03LogH0 q11EdgeS005G002082P03LogH1_exact hBridge32
theorem q11EdgeS005G002082P03LogP0_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P03LogP0 := by
  have hBridge1 : q11EdgeS005G002082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P03LogP1_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P03LogP1 := by
  have hBridge1 : q11EdgeS005G002082P03LogP1 = N3.frac (368479433411295243129) (1167082248586216927980409) := by simp only [q11EdgeS005G002082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (368479433411295243129 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP0 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (368479433411295243129 : Int) * 1167082248586216927980409 = (368479433411295243129 : Int) * 1167082248586216927980409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP0 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 0 q11EdgeS005G002082P03LogP0 q11EdgeS005G002082P03LogP1 q11EdgeS005G002082P03LogP0_exact hBridge19
theorem q11EdgeS005G002082P03LogP2_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P03LogP2 := by
  have hBridge1 : q11EdgeS005G002082P03LogP2 = N3.frac (135777092847109165136705908734543221710641) (1362080974965060244589709958009652032327487807281) := by simp only [q11EdgeS005G002082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP1 = N3.frac (368479433411295243129) (1167082248586216927980409) := by simp only [q11EdgeS005G002082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1362080974965060244589709958009652032327487807281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (368479433411295243129 : Int) * (368479433411295243129 : Int) * (1362080974965060244589709958009652032327487807281 : Int) = (135777092847109165136705908734543221710641 : Int) * 1167082248586216927980409 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP1 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (135777092847109165136705908734543221710641) (1362080974965060244589709958009652032327487807281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1362080974965060244589709958009652032327487807281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1362080974965060244589709958009652032327487807281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135777092847109165136705908734543221710641 : Int) * 1362080974965060244589709958009652032327487807281 = (135777092847109165136705908734543221710641 : Int) * 1362080974965060244589709958009652032327487807281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP1 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 1 q11EdgeS005G002082P03LogP1 q11EdgeS005G002082P03LogP2 q11EdgeS005G002082P03LogP1_exact hBridge19
theorem q11EdgeS005G002082P03LogP3_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P03LogP3 := by
  have hBridge1 : q11EdgeS005G002082P03LogP3 = N3.frac (50031066242535613272577331637959901105075124840790041381435689) (1589660527018729156515766530999658196330203343266709747064396039135557929) := by simp only [q11EdgeS005G002082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP2 = N3.frac (135777092847109165136705908734543221710641) (1362080974965060244589709958009652032327487807281) := by simp only [q11EdgeS005G002082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (1362080974965060244589709958009652032327487807281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1589660527018729156515766530999658196330203343266709747064396039135557929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (135777092847109165136705908734543221710641 : Int) * (368479433411295243129 : Int) * (1589660527018729156515766530999658196330203343266709747064396039135557929 : Int) = (50031066242535613272577331637959901105075124840790041381435689 : Int) * 1362080974965060244589709958009652032327487807281 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP2 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (50031066242535613272577331637959901105075124840790041381435689) (1589660527018729156515766530999658196330203343266709747064396039135557929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1589660527018729156515766530999658196330203343266709747064396039135557929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1589660527018729156515766530999658196330203343266709747064396039135557929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50031066242535613272577331637959901105075124840790041381435689 : Int) * 1589660527018729156515766530999658196330203343266709747064396039135557929 = (50031066242535613272577331637959901105075124840790041381435689 : Int) * 1589660527018729156515766530999658196330203343266709747064396039135557929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP2 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 2 q11EdgeS005G002082P03LogP2 q11EdgeS005G002082P03LogP3 q11EdgeS005G002082P03LogP2_exact hBridge19
theorem q11EdgeS005G002082P03LogP4_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P03LogP4 := by
  have hBridge1 : q11EdgeS005G002082P03LogP4 = N3.frac (18435418942012502815213359152994238600422936754303198967480726895103899734332630881) (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961) := by simp only [q11EdgeS005G002082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP3 = N3.frac (50031066242535613272577331637959901105075124840790041381435689) (1589660527018729156515766530999658196330203343266709747064396039135557929) := by simp only [q11EdgeS005G002082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (1589660527018729156515766530999658196330203343266709747064396039135557929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50031066242535613272577331637959901105075124840790041381435689 : Int) * (368479433411295243129 : Int) * (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 : Int) = (18435418942012502815213359152994238600422936754303198967480726895103899734332630881 : Int) * 1589660527018729156515766530999658196330203343266709747064396039135557929 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP3 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (18435418942012502815213359152994238600422936754303198967480726895103899734332630881) (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18435418942012502815213359152994238600422936754303198967480726895103899734332630881 : Int) * 1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 = (18435418942012502815213359152994238600422936754303198967480726895103899734332630881 : Int) * 1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP3 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 3 q11EdgeS005G002082P03LogP3 q11EdgeS005G002082P03LogP4 q11EdgeS005G002082P03LogP3_exact hBridge19
theorem q11EdgeS005G002082P03LogP5_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P03LogP5 := by
  have hBridge1 : q11EdgeS005G002082P03LogP5 = N3.frac (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649) (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049) := by simp only [q11EdgeS005G002082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP4 = N3.frac (18435418942012502815213359152994238600422936754303198967480726895103899734332630881) (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961) := by simp only [q11EdgeS005G002082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18435418942012502815213359152994238600422936754303198967480726895103899734332630881 : Int) * (368479433411295243129 : Int) * (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 : Int) = (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649 : Int) * 1855264582361769072770202015654122691467215082950725648948261789010432078094220353901717396612961 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP4 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649) (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649 : Int) * 2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 = (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649 : Int) * 2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP4 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 4 q11EdgeS005G002082P03LogP4 q11EdgeS005G002082P03LogP5 q11EdgeS005G002082P03LogP4_exact hBridge19
theorem q11EdgeS005G002082P03LogP6_exact : (q11EdgeS005G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P03LogP6 := by
  have hBridge1 : q11EdgeS005G002082P03LogP6 = N3.frac (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721) (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041) := by simp only [q11EdgeS005G002082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P03LogP5 = N3.frac (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649) (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049) := by simp only [q11EdgeS005G002082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge10 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge9.trans hBridge8
  have hInt11 : (2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6793072726452627032200726652661652804590120168917691520212808041048182783139146181377548399759108466649 : Int) * (368479433411295243129 : Int) * (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 : Int) = (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721 : Int) * 2165246360505142102768495717895451558876894484347962084599901559017965555858448502503518485877155825029647056886763481049 * 1167082248586216927980409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P03LogP5 * (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721) (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721 : Int) * 2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 = (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721 : Int) * 2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P03LogP5 * (q11EdgeS005G002082P03LogY ^ 2)) = q11EdgeS005G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03LogY ^ 2) 5 q11EdgeS005G002082P03LogP5 q11EdgeS005G002082P03LogP6 q11EdgeS005G002082P03LogP5_exact hBridge19
def q11EdgeS005G002082P03LogPositive : QI := ⟨((723045465697 : Rat) / 1099511627776), ((723045465699 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P03LogPositive_exact : logPos q11EdgeS005G002082P03LogArgument q11EdgeS005G002082P03LogK = q11EdgeS005G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P03LogArgument q11EdgeS005G002082P03LogK q11EdgeS005G002082P03LogDown q11EdgeS005G002082P03LogUp q11EdgeS005G002082P03LogY q11EdgeS005G002082P03LogH0 q11EdgeS005G002082P03LogP6 q11EdgeS005G002082P03LogPositive
    q11EdgeS005G002082P03LogDown_exact q11EdgeS005G002082P03LogUp_exact q11EdgeS005G002082P03LogY_exact q11EdgeS005G002082P03LogH0_exact q11EdgeS005G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03LogDown = N3.frac (530559995765) (549755813888) := by simp only [q11EdgeS005G002082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P03LogUp = N3.frac (1061119991531) (1099511627776) := by simp only [q11EdgeS005G002082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P03LogY = N3.frac (-19195818123) (1080315809653) := by simp only [q11EdgeS005G002082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P03LogH0 = N3.frac (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268) (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865) := by simp only [q11EdgeS005G002082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P03LogP6 = N3.frac (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721) (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041) := by simp only [q11EdgeS005G002082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (530559995765 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1080315809653 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-19195818123 : Int) * 1 < (0 : Int) * 1080315809653 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P03LogY) = N3.frac (19195818123) (1080315809653) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19195818123) (1080315809653))
  have hInt18 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-19195818123 : Int) * (833707597529276567251375585303785560047405371544112571532670546541288901698242447904625506632451434492149010691301071636268 : Int) * (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) = (-16003699409935277152723183757054139314063688770214024594578971163885588466997887858735493675743267946141741280644597869364794538484964 : Int) * 1080315809653 * 833619848794479709565870851389748850167604376473965402570962100221916739005502673463854617062704992636414116901403940203865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0) = N3.frac (-16003699409935277152723183757054139314063688770214024594578971163885588466997887858735493675743267946141741280644597869364794538484964) (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-16003699409935277152723183757054139314063688770214024594578971163885588466997887858735493675743267946141741280644597869364794538484964 : Int) * (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) = (-32007398819870554305446367514108278628127377540428049189157942327771176933995775717470987351486535892283482561289195738729589076969928 : Int) * 1 * 900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) = N3.frac (-32007398819870554305446367514108278628127377540428049189157942327771176933995775717470987351486535892283482561289195738729589076969928) (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2729980295950399385813099478854695459607121737678038215794109422331801336158931262727900104939123625328553656719808297343301367575664078339821291793013352773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19195818123 : Int) * (2503107589364986608805108644070509346815172102483533397103252028898623618674193094812961203780444325597210331839682842904721 : Int) * (2729980295950399385813099478854695459607121737678038215794109422331801336158931262727900104939123625328553656719808297343301367575664078339821291793013352773 : Int) = (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 1080315809653 * 2527020591161463730634588596259549050299639008459954827218268468529161389148373441616471103186057323491466396267353651751216234383662414114769041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) = N3.frac (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683) (2729980295950399385813099478854695459607121737678038215794109422331801336158931262727900104939123625328553656719808297343301367575664078339821291793013352773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1080315809653 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-19195818123 : Int) * (-19195818123 : Int) * (1167082248586216927980409 : Int) = (368479433411295243129 : Int) * 1080315809653 * 1080315809653 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) = N3.frac (368479433411295243129) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P03LogY ^ 2) = (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogY) := pow_two q11EdgeS005G002082P03LogY
  have hBridge39 : (q11EdgeS005G002082P03LogY ^ 2) = N3.frac (368479433411295243129) (1167082248586216927980409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1167082248586216927980409 - (368479433411295243129 : Int) * 1) * (1167082248586216927980409 : Int) = (1166713769152805632737280 : Int) * 1 * 1167082248586216927980409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2)) = N3.frac (1166713769152805632737280) (1167082248586216927980409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2729980295950399385813099478854695459607121737678038215794109422331801336158931262727900104939123625328553656719808297343301367575664078339821291793013352773 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1167082248586216927980409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2729118367329777845759266779814213214323594043473547209295571879503432448351395626471285271825154143612120241228993720965001451464412683806251579915538268160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1166713769152805632737280 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 1167082248586216927980409 * (2729118367329777845759266779814213214323594043473547209295571879503432448351395626471285271825154143612120241228993720965001451464412683806251579915538268160 : Int) = (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 2729980295950399385813099478854695459607121737678038215794109422331801336158931262727900104939123625328553656719808297343301367575664078339821291793013352773 * (1166713769152805632737280 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))) = N3.frac (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683) (2729118367329777845759266779814213214323594043473547209295571879503432448351395626471285271825154143612120241228993720965001451464412683806251579915538268160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2729118367329777845759266779814213214323594043473547209295571879503432448351395626471285271825154143612120241228993720965001451464412683806251579915538268160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * (1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 : Int) = (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 1 * 2729118367329777845759266779814213214323594043473547209295571879503432448351395626471285271825154143612120241228993720965001451464412683806251579915538268160 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2)))) = N3.frac (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683) (1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1061119991531 : Int) * 549755813888 - (530559995765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1061119991530 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (530559995765 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1061119991530 : Int) = (1 : Int) * 1099511627776 * (530559995765 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) / q11EdgeS005G002082P03LogDown) = N3.frac (1) (1061119991530) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-32007398819870554305446367514108278628127377540428049189157942327771176933995775717470987351486535892283482561289195738729589076969928 : Int) * 1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 - (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845) * (21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832 : Int) = (-746869458358164746696165915259480288095741569310298576879331774811867793157376517151606656767212114092939021639601612417463257345014949164751998676202194035 : Int) * 900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 * 1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) = N3.frac (-746869458358164746696165915259480288095741569310298576879331774811867793157376517151606656767212114092939021639601612417463257345014949164751998676202194035) (21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-746869458358164746696165915259480288095741569310298576879331774811867793157376517151606656767212114092939021639601612417463257345014949164751998676202194035 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832) * (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Int) = (6589446995236925902904158662946158781215053325079955183241302176913685847494756559881923940373916786307161927342613843298457057531526414184997583448526311442818663883379697 : Int) * 21014211428439289412346354204569441750291674134746313511575903472176429852305746323828896593053686905813325857463251651430511176275977665308137165349644664832 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogK : Rat) * L2.lo)) = N3.frac (6589446995236925902904158662946158781215053325079955183241302176913685847494756559881923940373916786307161927342613843298457057531526414184997583448526311442818663883379697) (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-32007398819870554305446367514108278628127377540428049189157942327771176933995775717470987351486535892283482561289195738729589076969928 : Int) * 1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 + (48049198027751252006953415884832639809435572976217423693190360998568718989101917041812097970824549298291442886171027846402605334058683 : Int) * 900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845) * (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) = (-3734347291790823733473429999801127747669637020505228657866005795821001482538131270164253701111738875240256045110501081495379404520604407535413992159565932993 : Int) * 900572701893219783436534057955148969333141306721858159153959009088417312874283106705360178662378412790293119750939189233742815354908845 * 1364559183664888922879633389907106607161797021736773604647785939751716224175697813235642635912577071806060120614496860482500725732206341903125789957769134080 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) = N3.frac (-3734347291790823733473429999801127747669637020505228657866005795821001482538131270164253701111738875240256045110501081495379404520604407535413992159565932993) (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1061119991530 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3734347291790823733473429999801127747669637020505228657866005795821001482538131270164253701111738875240256045110501081495379404520604407535413992159565932993 : Int) * 1061119991530 + (1 : Int) * 105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160) * (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) = (-3734347291691804717734505551698724771144644163978023567528288400315925848030372700405655411121471988193711858012627236872426560154686181829831909027760925121 : Int) * 105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 * 1061119991530 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) / q11EdgeS005G002082P03LogDown)) = N3.frac (-3734347291691804717734505551698724771144644163978023567528288400315925848030372700405655411121471988193711858012627236872426560154686181829831909027760925121) (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3734347291691804717734505551698724771144644163978023567528288400315925848030372700405655411121471988193711858012627236872426560154686181829831909027760925121 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160) * (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Int) = (6589446995246369092129488546687620832262931156881972063812651210690650481943226618581842689417964839465934179725907878231924574989269565110736932836136740575331775553563663 : Int) * 105071057142196447061731771022847208751458370673731567557879517360882149261528731619144482965268434529066629287316258257152555881379888326540685826748223324160 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) / q11EdgeS005G002082P03LogDown)) + ((q11EdgeS005G002082P03LogK : Rat) * L2.hi)) = N3.frac (6589446995246369092129488546687620832262931156881972063812651210690650481943226618581842689417964839465934179725907878231924574989269565110736932836136740575331775553563663) (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (723045465697 : Int) * 10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 ≤ (6589446995236925902904158662946158781215053325079955183241302176913685847494756559881923940373916786307161927342613843298457057531526414184997583448526311442818663883379697 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6589446995236925902904158662946158781215053325079955183241302176913685847494756559881923940373916786307161927342613843298457057531526414184997583448526311442818663883379697 : Int) * 1099511627776 < ((723045465697 : Int)+1) * 10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogK : Rat) * L2.lo))) = N3.frac (723045465697) 1099511627776 := root129_rdn_cert (723045465697 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((723045465699 : Int)-1) * 10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 < (6589446995246369092129488546687620832262931156881972063812651210690650481943226618581842689417964839465934179725907878231924574989269565110736932836136740575331775553563663 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6589446995246369092129488546687620832262931156881972063812651210690650481943226618581842689417964839465934179725907878231924574989269565110736932836136740575331775553563663 : Int) * 1099511627776 ≤ (723045465699 : Int) * 10020356859416622835324456312451096415658795421002537494457198844993796278145669137873123451735347226053870133144021821704154575479496796278065283465216000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) / q11EdgeS005G002082P03LogDown)) + ((q11EdgeS005G002082P03LogK : Rat) * L2.hi))) = N3.frac (723045465699) 1099511627776 := root129_rup_cert (723045465699 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P03LogPositive.lo = N3.frac (723045465697) (1099511627776) := by simp only [q11EdgeS005G002082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P03LogPositive.hi = N3.frac (723045465699) (1099511627776) := by simp only [q11EdgeS005G002082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (723045465697 : Int) * 1099511627776 = (723045465697 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogK : Rat) * L2.lo))) = q11EdgeS005G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (723045465699 : Int) * 1099511627776 = (723045465699 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P03LogY * q11EdgeS005G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P03LogY) * q11EdgeS005G002082P03LogP6) / ((1 : Rat) - (q11EdgeS005G002082P03LogY ^ 2))))) + ((q11EdgeS005G002082P03LogUp - q11EdgeS005G002082P03LogDown) / q11EdgeS005G002082P03LogDown)) + ((q11EdgeS005G002082P03LogK : Rat) * L2.hi))) = q11EdgeS005G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P03LogValue : QI := ⟨((723045465697 : Rat) / 1099511627776), ((723045465699 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P03LogValue_exact : logI q11EdgeS005G002082P03LogArgument = q11EdgeS005G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P03LogArgument q11EdgeS005G002082P03LogK q11EdgeS005G002082P03LogPositive q11EdgeS005G002082P03LogValue q11EdgeS005G002082P03LogK_exact q11EdgeS005G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03LogArgument = N3.frac (29368274367404823739346441819839224906801) (15215413625423457905077843263789751562500) := by simp only [q11EdgeS005G002082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (15215413625423457905077843263789751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 15215413625423457905077843263789751562500 < (29368274367404823739346441819839224906801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P03LogPositive.lo = N3.frac (723045465697) (1099511627776) := by simp only [q11EdgeS005G002082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P03LogPositive.hi = N3.frac (723045465699) (1099511627776) := by simp only [q11EdgeS005G002082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P03LogValue.lo = N3.frac (723045465697) (1099511627776) := by simp only [q11EdgeS005G002082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P03LogValue.hi = N3.frac (723045465699) (1099511627776) := by simp only [q11EdgeS005G002082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (723045465697 : Int) * 1099511627776 = (723045465697 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P03LogPositive.lo = q11EdgeS005G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (723045465699 : Int) * 1099511627776 = (723045465699 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P03LogPositive.hi = q11EdgeS005G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P03AtanMagnitude : Rat := ((34704284810886380717 : Rat) / 45373496803125000000)
def q11EdgeS005G002082P03AtanReduced : Rat := ((34704284810886380717 : Rat) / 45373496803125000000)
def q11EdgeS005G002082P03AtanRatio : Rat := ((2696648834170522868 : Rat) / 285606841645159142151)
def q11EdgeS005G002082P03AtanDown : Rat := ((2595348147 : Rat) / 274877906944)
def q11EdgeS005G002082P03AtanUp : Rat := ((10381392589 : Rat) / 1099511627776)
def q11EdgeS005G002082P03AtanIndex : Nat := 3
theorem q11EdgeS005G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P03AtanArgument = q11EdgeS005G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P03AtanArgument = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 45373496803125000000 ≤ (34704284810886380717 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P03AtanMagnitude = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34704284810886380717 : Int) * 45373496803125000000 = (34704284810886380717 : Int) * 45373496803125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P03AtanArgument = q11EdgeS005G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P03AtanMagnitude = q11EdgeS005G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P03AtanMagnitude = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (34704284810886380717 : Int) * 1 ≤ (1 : Int) * 45373496803125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P03AtanReduced = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34704284810886380717 : Int) * 45373496803125000000 = (34704284810886380717 : Int) * 45373496803125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P03AtanMagnitude = q11EdgeS005G002082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P03AtanIndex_exact : atIdx q11EdgeS005G002082P03AtanReduced = q11EdgeS005G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P03AtanReduced = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 45373496803125000000 ≤ (34704284810886380717 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 45373496803125000000 ≤ (34704284810886380717 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 45373496803125000000 ≤ (34704284810886380717 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082P03AtanIndex]
theorem q11EdgeS005G002082P03AtanRatio_exact : (q11EdgeS005G002082P03AtanReduced - (q11EdgeS005G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P03AtanReduced * ((q11EdgeS005G002082P03AtanIndex : Rat) / 4)) = q11EdgeS005G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P03AtanReduced = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((34704284810886380717 : Int) * 4 - (3 : Int) * 45373496803125000000) * (45373496803125000000 : Int) = (674162208542630717 : Int) * 45373496803125000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P03AtanReduced - ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (674162208542630717) (45373496803125000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34704284810886380717 : Int) * (3 : Int) * (60497995737500000000 : Int) = (34704284810886380717 : Int) * 45373496803125000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P03AtanReduced * ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (34704284810886380717) (60497995737500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 60497995737500000000 + (34704284810886380717 : Int) * 1) * (60497995737500000000 : Int) = (95202280548386380717 : Int) * 1 * 60497995737500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P03AtanReduced * ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (95202280548386380717) (60497995737500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45373496803125000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (285606841645159142151 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95202280548386380717 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (674162208542630717 : Int) * 60497995737500000000 * (285606841645159142151 : Int) = (2696648834170522868 : Int) * 45373496803125000000 * (95202280548386380717 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P03AtanReduced - ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P03AtanReduced * ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2696648834170522868) (285606841645159142151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P03AtanRatio = N3.frac (2696648834170522868) (285606841645159142151) := by simp only [q11EdgeS005G002082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (285606841645159142151 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (285606841645159142151 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2696648834170522868 : Int) * 285606841645159142151 = (2696648834170522868 : Int) * 285606841645159142151 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P03AtanReduced - ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P03AtanReduced * ((q11EdgeS005G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P03AtanDown_exact : rdn q11EdgeS005G002082P03AtanRatio = q11EdgeS005G002082P03AtanDown := by
  have hBridge1 : q11EdgeS005G002082P03AtanRatio = N3.frac (2696648834170522868) (285606841645159142151) := by simp only [q11EdgeS005G002082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (285606841645159142151 : Nat) := by decide +kernel
  have hInt3 : (10381392588 : Int) * 285606841645159142151 ≤ (2696648834170522868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2696648834170522868 : Int) * 1099511627776 < ((10381392588 : Int)+1) * 285606841645159142151 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P03AtanRatio) = N3.frac (10381392588) 1099511627776 := root129_rdn_cert (10381392588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10381392588 : Int) * 274877906944 = (2595348147 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P03AtanRatio) = q11EdgeS005G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P03AtanUp_exact : rup q11EdgeS005G002082P03AtanRatio = q11EdgeS005G002082P03AtanUp := by
  have hBridge1 : q11EdgeS005G002082P03AtanRatio = N3.frac (2696648834170522868) (285606841645159142151) := by simp only [q11EdgeS005G002082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (285606841645159142151 : Nat) := by decide +kernel
  have hInt3 : ((10381392589 : Int)-1) * 285606841645159142151 < (2696648834170522868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2696648834170522868 : Int) * 1099511627776 ≤ (10381392589 : Int) * 285606841645159142151 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P03AtanRatio) = N3.frac (10381392589) 1099511627776 := root129_rup_cert (10381392589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P03AtanUp = N3.frac (10381392589) (1099511627776) := by simp only [q11EdgeS005G002082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10381392589 : Int) * 1099511627776 = (10381392589 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P03AtanRatio) = q11EdgeS005G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P03AtanH0 : Rat := ((135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651 : Rat) / (55 * 2 ^ 380))
def q11EdgeS005G002082P03AtanH1 : Rat := ((1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143 : Rat) / (165 * 2 ^ 304))
def q11EdgeS005G002082P03AtanH2 : Rat := ((4744648489488189235373681133532190465592681592240685388106485720559331 : Rat) / (55 * 2 ^ 228))
def q11EdgeS005G002082P03AtanH3 : Rat := ((62794544488784265695481480954949640271180303351 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G002082P03AtanH4 : Rat := ((831075878497020330608015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P03AtanP1 : Rat := ((6735832004136333609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G002082P03AtanP2 : Rat := ((45371432787947296589464631724942964881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G002082P03AtanP3 : Rat := ((305614349046575997010077702244779652541005221245386985529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G002082P03AtanP4 : Rat := ((2058566913231218994446395112072326528031161103036459656791550152454799344161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G002082P03AtanP5 : Rat := ((13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G002082P03AtanP6 : Rat := ((93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G002082P03AtanH6_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 6 0 = q11EdgeS005G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P03AtanH5_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 5 1 = q11EdgeS005G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6735832004136333609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH6)) = q11EdgeS005G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 5 0 q11EdgeS005G002082P03AtanH6 q11EdgeS005G002082P03AtanH5 q11EdgeS005G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ae4d8d3638df7a8 : q11EdgeS005G002082P03AtanH4 = N3.frac (831075878497020330608015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanH4_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 4 2 = q11EdgeS005G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH4 = N3.frac (831075878497020330608015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ae4d8d3638df7a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6735832004136333609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-6735832004136333609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH5) = N3.frac (-6735832004136333609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-6735832004136333609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831075878497020330608015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH5)) = N3.frac (831075878497020330608015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831075878497020330608015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831075878497020330608015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH5)) = q11EdgeS005G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 4 1 q11EdgeS005G002082P03AtanH5 q11EdgeS005G002082P03AtanH4 q11EdgeS005G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5a1706d21ef0218 : q11EdgeS005G002082P03AtanH3 = N3.frac (62794544488784265695481480954949640271180303351) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanH3_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 3 3 = q11EdgeS005G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH3 = N3.frac (62794544488784265695481480954949640271180303351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c5a1706d21ef0218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH4 = N3.frac (831075878497020330608015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ae4d8d3638df7a8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6735832004136333609 : Int) * (831075878497020330608015 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-621998611138438726157385832592247094364015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH4) = N3.frac (-621998611138438726157385832592247094364015) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-621998611138438726157385832592247094364015 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62794544488784265695481480954949640271180303351 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH4)) = N3.frac (62794544488784265695481480954949640271180303351) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62794544488784265695481480954949640271180303351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62794544488784265695481480954949640271180303351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH4)) = q11EdgeS005G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 3 2 q11EdgeS005G002082P03AtanH4 q11EdgeS005G002082P03AtanH3 q11EdgeS005G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e969395b5790da57 : q11EdgeS005G002082P03AtanH2 = N3.frac (4744648489488189235373681133532190465592681592240685388106485720559331) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanH2_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 2 4 = q11EdgeS005G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH2 = N3.frac (4744648489488189235373681133532190465592681592240685388106485720559331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e969395b5790da57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH3 = N3.frac (62794544488784265695481480954949640271180303351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c5a1706d21ef0218
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6735832004136333609 : Int) * (62794544488784265695481480954949640271180303351 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-60424786064673697542704356652906593491165225291073713549936660537 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH3) = N3.frac (-60424786064673697542704356652906593491165225291073713549936660537) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-60424786064673697542704356652906593491165225291073713549936660537 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744648489488189235373681133532190465592681592240685388106485720559331 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH3)) = N3.frac (4744648489488189235373681133532190465592681592240685388106485720559331) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744648489488189235373681133532190465592681592240685388106485720559331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744648489488189235373681133532190465592681592240685388106485720559331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH3)) = q11EdgeS005G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 2 3 q11EdgeS005G002082P03AtanH3 q11EdgeS005G002082P03AtanH2 q11EdgeS005G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_827e4c1ef6af0711 : q11EdgeS005G002082P03AtanH1 = N3.frac (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanH1_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 1 5 = q11EdgeS005G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH1 = N3.frac (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_827e4c1ef6af0711
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH2 = N3.frac (4744648489488189235373681133532190465592681592240685388106485720559331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e969395b5790da57
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6735832004136333609 : Int) * (4744648489488189235373681133532190465592681592240685388106485720559331 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-31959155143871657683646653679870570514912499941046127313560866512106665405220143093855579 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH2) = N3.frac (-31959155143871657683646653679870570514912499941046127313560866512106665405220143093855579) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-31959155143871657683646653679870570514912499941046127313560866512106665405220143093855579 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH2)) = N3.frac (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH2)) = q11EdgeS005G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 1 4 q11EdgeS005G002082P03AtanH2 q11EdgeS005G002082P03AtanH1 q11EdgeS005G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74ac6426090dd57b : q11EdgeS005G002082P03AtanH0 = N3.frac (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanH0_exact : hsum (-q11EdgeS005G002082P03AtanDown ^ 2) 0 6 = q11EdgeS005G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge8 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (-6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P03AtanH0 = N3.frac (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_74ac6426090dd57b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P03AtanH1 = N3.frac (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_827e4c1ef6af0711
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6735832004136333609 : Int) * (1792495781708916140943181265839213170013747448926200762177862912832319223795520641012108124143 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-4024650151238097524451635946995380184889980510546254432444497957715618954666662925730691620377999528611545074029 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH1) = N3.frac (-4024650151238097524451635946995380184889980510546254432444497957715618954666662925730691620377999528611545074029) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-4024650151238097524451635946995380184889980510546254432444497957715618954666662925730691620377999528611545074029 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH1)) = N3.frac (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P03AtanDown ^ 2)) * q11EdgeS005G002082P03AtanH1)) = q11EdgeS005G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P03AtanDown ^ 2) 0 5 q11EdgeS005G002082P03AtanH1 q11EdgeS005G002082P03AtanH0 q11EdgeS005G002082P03AtanH1_exact hBridge33
theorem q11EdgeS005G002082P03AtanP0_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca380f316bcbc33f : q11EdgeS005G002082P03AtanP1 = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP1_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP1 = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca380f316bcbc33f
  have hBridge2 : q11EdgeS005G002082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP0 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6735832004136333609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (6735832004136333609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP0 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 0 q11EdgeS005G002082P03AtanP0 q11EdgeS005G002082P03AtanP1 q11EdgeS005G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eaeaf8531e726340 : q11EdgeS005G002082P03AtanP2 = N3.frac (45371432787947296589464631724942964881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP2_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP2 = N3.frac (45371432787947296589464631724942964881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eaeaf8531e726340
  have hBridge2 : q11EdgeS005G002082P03AtanP1 = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca380f316bcbc33f
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6735832004136333609 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (45371432787947296589464631724942964881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP1 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (45371432787947296589464631724942964881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45371432787947296589464631724942964881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (45371432787947296589464631724942964881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP1 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 1 q11EdgeS005G002082P03AtanP1 q11EdgeS005G002082P03AtanP2 q11EdgeS005G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4517e4a6313a2ccd : q11EdgeS005G002082P03AtanP3 = N3.frac (305614349046575997010077702244779652541005221245386985529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP3_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP3 = N3.frac (305614349046575997010077702244779652541005221245386985529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4517e4a6313a2ccd
  have hBridge2 : q11EdgeS005G002082P03AtanP2 = N3.frac (45371432787947296589464631724942964881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eaeaf8531e726340
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45371432787947296589464631724942964881 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (305614349046575997010077702244779652541005221245386985529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP2 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (305614349046575997010077702244779652541005221245386985529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305614349046575997010077702244779652541005221245386985529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (305614349046575997010077702244779652541005221245386985529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP2 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 2 q11EdgeS005G002082P03AtanP2 q11EdgeS005G002082P03AtanP3 q11EdgeS005G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d25c6bc57d76421 : q11EdgeS005G002082P03AtanP4 = N3.frac (2058566913231218994446395112072326528031161103036459656791550152454799344161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP4_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP4 = N3.frac (2058566913231218994446395112072326528031161103036459656791550152454799344161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d25c6bc57d76421
  have hBridge2 : q11EdgeS005G002082P03AtanP3 = N3.frac (305614349046575997010077702244779652541005221245386985529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4517e4a6313a2ccd
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305614349046575997010077702244779652541005221245386985529 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2058566913231218994446395112072326528031161103036459656791550152454799344161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP3 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (2058566913231218994446395112072326528031161103036459656791550152454799344161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2058566913231218994446395112072326528031161103036459656791550152454799344161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2058566913231218994446395112072326528031161103036459656791550152454799344161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP3 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 3 q11EdgeS005G002082P03AtanP3 q11EdgeS005G002082P03AtanP4 q11EdgeS005G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9e0b3b25c3cd770 : q11EdgeS005G002082P03AtanP5 = N3.frac (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP5_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP5 = N3.frac (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d9e0b3b25c3cd770
  have hBridge2 : q11EdgeS005G002082P03AtanP4 = N3.frac (2058566913231218994446395112072326528031161103036459656791550152454799344161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d25c6bc57d76421
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2058566913231218994446395112072326528031161103036459656791550152454799344161 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP4 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP4 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 4 q11EdgeS005G002082P03AtanP4 q11EdgeS005G002082P03AtanP5 q11EdgeS005G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5b7caeb01ebcc18 : q11EdgeS005G002082P03AtanP6 = N3.frac (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanP6_exact : (q11EdgeS005G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P03AtanP6 = N3.frac (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a5b7caeb01ebcc18
  have hBridge2 : q11EdgeS005G002082P03AtanP5 = N3.frac (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d9e0b3b25c3cd770
  have hBridge3 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2595348147 : Int) * (2595348147 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6735832004136333609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P03AtanDown ^ 2) = (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanDown) := pow_two q11EdgeS005G002082P03AtanDown
  have hBridge10 : (q11EdgeS005G002082P03AtanDown ^ 2) = N3.frac (6735832004136333609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13866160896798987811373528395308171792919277811705854392708760877269409978786537332604302207049 : Int) * (6735832004136333609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P03AtanP5 * (q11EdgeS005G002082P03AtanDown ^ 2)) = N3.frac (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P03AtanP5 * (q11EdgeS005G002082P03AtanDown ^ 2)) = q11EdgeS005G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P03AtanDown ^ 2) 5 q11EdgeS005G002082P03AtanP5 q11EdgeS005G002082P03AtanP6 q11EdgeS005G002082P03AtanP5_exact hBridge19
def q11EdgeS005G002082P03AtanSeries : QI := ⟨((345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811 : Rat) / (715 * 2 ^ 494)), ((345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS005G002082P03AtanShifted : QI := ⟨((2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Rat) / (68187713623046875 * 2 ^ 494)), ((2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS005G002082P03AtanPositive : QI := ⟨((2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Rat) / (68187713623046875 * 2 ^ 494)), ((2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS005G002082P03AtanValue : QI := ⟨((179479508929 : Rat) / 274877906944), ((358959017859 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5beba7fed6fdff1f : q11EdgeS005G002082P03AtanSeries.lo = N3.frac (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcba8d3fd568a6fb : q11EdgeS005G002082P03AtanSeries.hi = N3.frac (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanSeries_exact : atser q11EdgeS005G002082P03AtanRatio = q11EdgeS005G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P03AtanRatio q11EdgeS005G002082P03AtanDown q11EdgeS005G002082P03AtanUp q11EdgeS005G002082P03AtanH0 q11EdgeS005G002082P03AtanP6 q11EdgeS005G002082P03AtanSeries
    q11EdgeS005G002082P03AtanDown_exact q11EdgeS005G002082P03AtanUp_exact q11EdgeS005G002082P03AtanH0_exact q11EdgeS005G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03AtanDown = N3.frac (2595348147) (274877906944) := by simp only [q11EdgeS005G002082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P03AtanUp = N3.frac (10381392589) (1099511627776) := by simp only [q11EdgeS005G002082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P03AtanH0 = N3.frac (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_74ac6426090dd57b
  have hBridge7 : q11EdgeS005G002082P03AtanP6 = N3.frac (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a5b7caeb01ebcc18
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (2595348147 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (2595348147 : Int) * (135440371649954784194684748708296677074776713761714426666639814079136952970566994813810809559546519515744172171605651 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (351514917590701481793459949809238424372279124500214936792431028186712602251387195529382494598938945585485974571625692337578697 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) = N3.frac (351514917590701481793459949809238424372279124500214936792431028186712602251387195529382494598938945585485974571625692337578697) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2595348147 : Int) * (93400130343162387012691010319391111378672073800376065642315137344080896521623463977005433549495666485009655409841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) = N3.frac (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat)) = N3.frac (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((351514917590701481793459949809238424372279124500214936792431028186712602251387195529382494598938945585485974571625692337578697 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) - ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat))) = N3.frac (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((351514917590701481793459949809238424372279124500214936792431028186712602251387195529382494598938945585485974571625692337578697 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (242405855215684975253484479115989599084907182058453269867932956496010856205494202664442302571615210796399812445039364914627 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (345276311132274940727850527476478406265230444530810278282713759705681851362808291329585248740791054532206371230839480977811241726372562659711774999781 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) + ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat))) = N3.frac (345276311132274940727850527476478406265230444530810278282713759705681851362808291329585248740791054532206371230839480977811241726372562659711774999781) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10381392589 : Int) * 274877906944 - (2595348147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P03AtanUp - q11EdgeS005G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((345276311132274940727850527476478406265230444530810278282713759705681851362808291329585248740791054532206371230839480977811241726372562659711774999781 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) + ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P03AtanUp - q11EdgeS005G002082P03AtanDown)) = N3.frac (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P03AtanSeries.lo = N3.frac (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5beba7fed6fdff1f
  have hBridge52 : q11EdgeS005G002082P03AtanSeries.hi = N3.frac (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcba8d3fd568a6fb
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) - ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat))) = q11EdgeS005G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanH0) + ((q11EdgeS005G002082P03AtanDown * q11EdgeS005G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P03AtanUp - q11EdgeS005G002082P03AtanDown)) = q11EdgeS005G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5586ed8252f28020 : q11EdgeS005G002082P03AtanShifted.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b2a225461b352ce : q11EdgeS005G002082P03AtanShifted.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanShifted_exact : atanS q11EdgeS005G002082P03AtanReduced = q11EdgeS005G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P03AtanReduced q11EdgeS005G002082P03AtanRatio q11EdgeS005G002082P03AtanIndex q11EdgeS005G002082P03AtanSeries q11EdgeS005G002082P03AtanShifted
    q11EdgeS005G002082P03AtanIndex_exact q11EdgeS005G002082P03AtanRatio_exact q11EdgeS005G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P03AtanSeries.lo = N3.frac (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5beba7fed6fdff1f
  have hBridge9 : q11EdgeS005G002082P03AtanSeries.hi = N3.frac (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcba8d3fd568a6fb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (345276311132274940727850500811834332539883166647517575523857860365891824932948605856960034179596871927844078142186198100138054122393193705381634390811 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082P03AtanSeries.lo) = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (345276311165535080751617498788015463714185532022832906947765434144162842877314345153654337712197557012868191990899973966513982028611106030237181658341 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082P03AtanSeries.hi) = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P03AtanShifted.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5586ed8252f28020
  have hBridge21 : q11EdgeS005G002082P03AtanShifted.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b2a225461b352ce
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082P03AtanSeries.lo) = q11EdgeS005G002082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082P03AtanSeries.hi) = q11EdgeS005G002082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_daf724b2925e83ee : q11EdgeS005G002082P03AtanPositive.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23bc60cb530cccb5 : q11EdgeS005G002082P03AtanPositive.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P03AtanPositive_exact : atanP q11EdgeS005G002082P03AtanMagnitude = q11EdgeS005G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P03AtanMagnitude q11EdgeS005G002082P03AtanReduced q11EdgeS005G002082P03AtanShifted q11EdgeS005G002082P03AtanPositive
    q11EdgeS005G002082P03AtanReduced_exact q11EdgeS005G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03AtanMagnitude = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (34704284810886380717 : Int) * 1 ≤ (1 : Int) * 45373496803125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P03AtanShifted.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5586ed8252f28020
  have hBridge10 : q11EdgeS005G002082P03AtanShifted.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b2a225461b352ce
  have hBridge11 : q11EdgeS005G002082P03AtanPositive.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_daf724b2925e83ee
  have hBridge12 : q11EdgeS005G002082P03AtanPositive.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23bc60cb530cccb5
  have hInt13 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P03AtanShifted.lo = q11EdgeS005G002082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P03AtanShifted.hi = q11EdgeS005G002082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P03AtanValue_exact : atanI q11EdgeS005G002082P03AtanArgument = q11EdgeS005G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P03AtanArgument q11EdgeS005G002082P03AtanMagnitude q11EdgeS005G002082P03AtanPositive q11EdgeS005G002082P03AtanValue
    q11EdgeS005G002082P03AtanMagnitude_exact q11EdgeS005G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03AtanArgument = N3.frac (34704284810886380717) (45373496803125000000) := by simp only [q11EdgeS005G002082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45373496803125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45373496803125000000 ≤ (34704284810886380717 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P03AtanPositive.lo = N3.frac (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_daf724b2925e83ee
  have hBridge10 : q11EdgeS005G002082P03AtanPositive.hi = N3.frac (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23bc60cb530cccb5
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (717918035716 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) ≤ (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78413541316292516703919400257156862186013421618478523392430724756385907915251520426334737387621608356569767916987857963069918334210211967089071744238842704887283712 rfl
  have hInt13 : (2277188720083488980169422784572917468682528477339441074028961144600977403075945534936785615273897818863972001390157835499644937545496849149203568125264360030763999787 : Int) * 1099511627776 < ((717918035716 : Int)+1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3409164917239855054292708754902396120017498565890043934208033691075084081547455383301819737128623328173549381695208603552938366994994669273531984255761157295112716287 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P03AtanPositive.lo) = N3.frac (717918035716) 1099511627776 := root129_rdn_cert (717918035716 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((717918035718 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78413545150928380658084595798302737048038322884585498693821906156979436234021731399244294608137241405074622910241005907432006943951974370438462748918866320627335167 rfl
  have hInt17 : (2277188720086660914302984577773769943002783372456205253802537678074603385588359931704367869520543666053671236058071008829193390884163335650245137482707555695696027093 : Int) * 1099511627776 ≤ (717918035718 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3409164913405219190338543559361250245155473664623936958906642509674490553228685172328910179908107695125044526701955455608576278385252906870182593251081133679372664832 rfl
  have hBridge18 : (rup q11EdgeS005G002082P03AtanPositive.hi) = N3.frac (717918035718) 1099511627776 := root129_rup_cert (717918035718 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P03AtanValue.lo = N3.frac (179479508929) (274877906944) := by simp only [q11EdgeS005G002082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P03AtanValue.hi = N3.frac (358959017859) (549755813888) := by simp only [q11EdgeS005G002082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (717918035716 : Int) * 274877906944 = (179479508929 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P03AtanPositive.lo) = q11EdgeS005G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (717918035718 : Int) * 549755813888 = (358959017859 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P03AtanPositive.hi) = q11EdgeS005G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P03 : EV := ⟨⟨((169348143547 : Rat) / 1099511627776), ((169348143551 : Rat) / 1099511627776)⟩, ⟨((723045465697 : Rat) / 2199023255552), ((723045465699 : Rat) / 2199023255552)⟩, ⟨((179479508929 : Rat) / 274877906944), ((358959017859 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G002082P03AtU_exact : edge q11EdgeS005G002082P03U q11EdgeS005G002082Y = q11EdgeS005G002082P03 := by
  refine q11Edge082_exact q11EdgeS005G002082P03U q11EdgeS005G002082Y q11EdgeS005G002082P03LogArgument q11EdgeS005G002082P03AtanArgument q11EdgeS005G002082P03LogValue q11EdgeS005G002082P03AtanValue q11EdgeS005G002082P03
    q11EdgeS005G002082P03LogArgument_exact q11EdgeS005G002082P03AtanArgument_exact q11EdgeS005G002082P03LogValue_exact q11EdgeS005G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P03U = N3.frac (104112854432659142151) (123350774725671901250) := by simp only [q11EdgeS005G002082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (123350774725671901250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 123350774725671901250 ≤ (104112854432659142151 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P03LogValue.lo = N3.frac (723045465697) (1099511627776) := by simp only [q11EdgeS005G002082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P03LogValue.hi = N3.frac (723045465699) (1099511627776) := by simp only [q11EdgeS005G002082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (723045465697 : Int) * (2199023255552 : Int) = (723045465697 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) = N3.frac (723045465697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (723045465699 : Int) * (2199023255552 : Int) = (723045465699 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) = N3.frac (723045465699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P03AtanValue.lo = N3.frac (179479508929) (274877906944) := by simp only [q11EdgeS005G002082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P03AtanValue.hi = N3.frac (358959017859) (549755813888) := by simp only [q11EdgeS005G002082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((723045465697 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1475977789855 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1475977789855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (104112854432659142151 : Int) * (-1475977789855 : Int) * (54250244442421676799476891648000 : Int) = (-30733652156202316112518650135621 : Int) * 123350774725671901250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-30733652156202316112518650135621) (54250244442421676799476891648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (179479508929 : Int) * (847660069412838699991826432 : Int) = (610770969346231979445234375 : Int) * 98680619780537521 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.lo) = N3.frac (610770969346231979445234375) (847660069412838699991826432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (54250244442421676799476891648000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-30733652156202316112518650135621 : Int) * 847660069412838699991826432 + (610770969346231979445234375 : Int) * 54250244442421676799476891648000) * (54250244442421676799476891648000 : Int) = (8355689881956530571976349864379 : Int) * 54250244442421676799476891648000 * 847660069412838699991826432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.lo)) = N3.frac (8355689881956530571976349864379) (54250244442421676799476891648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((723045465699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1475977789853 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1475977789853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (123350774725671901250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (104112854432659142151 : Int) * (-1475977789853 : Int) * (271251222212108383997384458240000 : Int) = (-153668260780803354853727932393803 : Int) * 123350774725671901250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-153668260780803354853727932393803) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (358959017859 : Int) * (1695320138825677399983652864 : Int) = (1221541938695866971150703125 : Int) * 98680619780537521 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.hi) = N3.frac (1221541938695866971150703125) (1695320138825677399983652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-153668260780803354853727932393803 : Int) * 1695320138825677399983652864 + (1221541938695866971150703125 : Int) * 271251222212108383997384458240000) * (271251222212108383997384458240000 : Int) = (41778449410535360530384567606197 : Int) * 271251222212108383997384458240000 * 1695320138825677399983652864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.hi)) = N3.frac (41778449410535360530384567606197) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54250244442421676799476891648000 : Nat) := by decide +kernel
  have hInt79 : (169348143547 : Int) * 54250244442421676799476891648000 ≤ (8355689881956530571976349864379 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8355689881956530571976349864379 : Int) * 1099511627776 < ((169348143547 : Int)+1) * 54250244442421676799476891648000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.lo))) = N3.frac (169348143547) 1099511627776 := root129_rdn_cert (169348143547 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (271251222212108383997384458240000 : Nat) := by decide +kernel
  have hInt83 : ((169348143551 : Int)-1) * 271251222212108383997384458240000 < (41778449410535360530384567606197 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (41778449410535360530384567606197 : Int) * 1099511627776 ≤ (169348143551 : Int) * 271251222212108383997384458240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.hi))) = N3.frac (169348143551) 1099511627776 := root129_rup_cert (169348143551 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P03.g.lo = N3.frac (169348143547) (1099511627776) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (169348143547 : Int) * 1099511627776 = (169348143547 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.lo))) = q11EdgeS005G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P03.g.hi = N3.frac (169348143551) (1099511627776) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (169348143551 : Int) * 1099511627776 = (169348143551 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P03AtanValue.hi))) = q11EdgeS005G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P03.l.lo = N3.frac (723045465697) (2199023255552) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (723045465697 : Int) * 2199023255552 = (723045465697 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.lo) = q11EdgeS005G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P03.l.hi = N3.frac (723045465699) (2199023255552) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (723045465699 : Int) * 2199023255552 = (723045465699 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P03LogValue.hi) = q11EdgeS005G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P03.a.lo = N3.frac (179479508929) (274877906944) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (179479508929 : Int) * 274877906944 = (179479508929 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P03AtanValue.lo = q11EdgeS005G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P03.a.hi = N3.frac (358959017859) (549755813888) := by simp only [q11EdgeS005G002082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (358959017859 : Int) * 549755813888 = (358959017859 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P03AtanValue.hi = q11EdgeS005G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P03_exact : edge (q11EdgeS005G002082X - pinnedEdge 3) q11EdgeS005G002082Y = q11EdgeS005G002082P03 := by
  rw [q11EdgeS005G002082P03U_exact]
  exact q11EdgeS005G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
