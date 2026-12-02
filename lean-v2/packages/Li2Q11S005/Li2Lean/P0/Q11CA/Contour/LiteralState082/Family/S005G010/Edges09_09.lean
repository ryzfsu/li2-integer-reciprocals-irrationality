/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G010.Coordinates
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

def q11EdgeS005G010082F00U : Rat := ((16768919039138590763781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082F00LogArgument : Rat := ((448872848330474080956635232452723400941415961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082F00AtanArgument : Rat := ((16768919039138590763781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082F00U_exact : q11EdgeS005G010082X + frequencyEdge 0 = q11EdgeS005G010082F00U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 2 + (1 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (16768919039138590763781 : Int) * 11394851455513409845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X + frequencyEdge 0) = N3.frac (16768919039138590763781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082F00U = N3.frac (16768919039138590763781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16768919039138590763781 : Int) * 11394851455513409845000 = (16768919039138590763781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X + frequencyEdge 0) = q11EdgeS005G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082F00LogArgument_exact : q11EdgeS005G010082F00U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082F00LogArgument := by
  have hBridge1 : q11EdgeS005G010082F00U = N3.frac (16768919039138590763781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16768919039138590763781 : Int) * (16768919039138590763781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (281196645741184718115812732452723400941415961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00U * q11EdgeS005G010082F00U) = N3.frac (281196645741184718115812732452723400941415961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00U ^ 2) = (q11EdgeS005G010082F00U * q11EdgeS005G010082F00U) := pow_two q11EdgeS005G010082F00U
  have hBridge8 : (q11EdgeS005G010082F00U ^ 2) = N3.frac (281196645741184718115812732452723400941415961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((281196645741184718115812732452723400941415961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082F00U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082F00LogArgument = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 = (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082F00U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082F00AtanArgument_exact : q11EdgeS005G010082F00U / q11EdgeS005G010082Y = q11EdgeS005G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G010082F00U = N3.frac (16768919039138590763781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16768919039138590763781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (16768919039138590763781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00U / q11EdgeS005G010082Y) = N3.frac (16768919039138590763781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082F00AtanArgument = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16768919039138590763781 : Int) * 12948984616150000000000 = (16768919039138590763781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F00U / q11EdgeS005G010082Y) = q11EdgeS005G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082F00LogK : Int := 2
def q11EdgeS005G010082F00LogDown : Rat := ((475133705401 : Rat) / 549755813888)
def q11EdgeS005G010082F00LogUp : Rat := ((950267410803 : Rat) / 1099511627776)
def q11EdgeS005G010082F00LogY : Rat := ((-74622108487 : Rat) / 1024889519289)
theorem q11EdgeS005G010082F00LogK_exact : logRed q11EdgeS005G010082F00LogArgument = q11EdgeS005G010082F00LogK := by
  have hBridge1 : q11EdgeS005G010082F00LogArgument = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (41452466882531067493466256010942945919529641 : Int) * 448872848330474080956635232452723400941415961 + (-143303362623014563485115498312617969596521666 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082F00LogArgument.num = (448872848330474080956635232452723400941415961 : Int) ∧ q11EdgeS005G010082F00LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (41452466882531067493466256010942945919529641) (-143303362623014563485115498312617969596521666) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 448872848330474080956635232452723400941415961 := by decide +kernel
  have hInt6 : (448872848330474080956635232452723400941415961 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 448872848330474080956635232452723400941415961 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (519370558772864299455530954475771696100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (448872848330474080956635232452723400941415961 : Int) * 1 * (519370558772864299455530954475771696100000000 : Int) = (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F00LogArgument / pow2z (2 : Int)) = N3.frac (448872848330474080956635232452723400941415961) (519370558772864299455530954475771696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (519370558772864299455530954475771696100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (448872848330474080956635232452723400941415961 : Int) * 3 ≤ (4 : Int) * 519370558772864299455530954475771696100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (519370558772864299455530954475771696100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 519370558772864299455530954475771696100000000 ≤ (448872848330474080956635232452723400941415961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 146 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 448872848330474080956635232452723400941415961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G010082F00LogDown_exact : rdn (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK) = q11EdgeS005G010082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogArgument = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (519370558772864299455530954475771696100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (448872848330474080956635232452723400941415961 : Int) * 1 * (519370558772864299455530954475771696100000000 : Int) = (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK) = N3.frac (448872848330474080956635232452723400941415961) (519370558772864299455530954475771696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519370558772864299455530954475771696100000000 : Nat) := by decide +kernel
  have hInt17 : (950267410802 : Int) * 519370558772864299455530954475771696100000000 ≤ (448872848330474080956635232452723400941415961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (448872848330474080956635232452723400941415961 : Int) * 1099511627776 < ((950267410802 : Int)+1) * 519370558772864299455530954475771696100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK)) = N3.frac (950267410802) 1099511627776 := root129_rdn_cert (950267410802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F00LogDown = N3.frac (475133705401) (549755813888) := by simp only [q11EdgeS005G010082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (950267410802 : Int) * 549755813888 = (475133705401 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK)) = q11EdgeS005G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F00LogUp_exact : rup (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK) = q11EdgeS005G010082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G010082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogArgument = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (519370558772864299455530954475771696100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (448872848330474080956635232452723400941415961 : Int) * 1 * (519370558772864299455530954475771696100000000 : Int) = (448872848330474080956635232452723400941415961 : Int) * 129842639693216074863882738618942924025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK) = N3.frac (448872848330474080956635232452723400941415961) (519370558772864299455530954475771696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519370558772864299455530954475771696100000000 : Nat) := by decide +kernel
  have hInt17 : ((950267410803 : Int)-1) * 519370558772864299455530954475771696100000000 < (448872848330474080956635232452723400941415961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (448872848330474080956635232452723400941415961 : Int) * 1099511627776 ≤ (950267410803 : Int) * 519370558772864299455530954475771696100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK)) = N3.frac (950267410803) 1099511627776 := root129_rup_cert (950267410803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082F00LogUp = N3.frac (950267410803) (1099511627776) := by simp only [q11EdgeS005G010082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (950267410803 : Int) * 1099511627776 = (950267410803 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082F00LogArgument / pow2z q11EdgeS005G010082F00LogK)) = q11EdgeS005G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082F00LogY_exact : logCoordinate q11EdgeS005G010082F00LogDown = q11EdgeS005G010082F00LogY := by
  have hBridge1 : q11EdgeS005G010082F00LogDown = N3.frac (475133705401) (549755813888) := by simp only [q11EdgeS005G010082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((475133705401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-74622108487 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082F00LogDown - (1 : Rat)) = N3.frac (-74622108487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((475133705401 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1024889519289 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082F00LogDown + (1 : Rat)) = N3.frac (1024889519289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-74622108487 : Int) * 549755813888 * (1024889519289 : Int) = (-74622108487 : Int) * 549755813888 * (1024889519289 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082F00LogDown - (1 : Rat)) / (q11EdgeS005G010082F00LogDown + (1 : Rat))) = N3.frac (-74622108487) (1024889519289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082F00LogDown = ((q11EdgeS005G010082F00LogDown - (1 : Rat)) / (q11EdgeS005G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082F00LogDown = N3.frac (-74622108487) (1024889519289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-74622108487 : Int) * 1024889519289 = (-74622108487 : Int) * 1024889519289 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082F00LogDown = q11EdgeS005G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082F00LogH0 : Rat := ((164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644 : Rat) / 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795)
def q11EdgeS005G010082F00LogH1 : Rat := ((52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721 : Rat) / 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395)
def q11EdgeS005G010082F00LogH2 : Rat := ((29859324153553242455205699291389508487860977634662102263266556392237665824 : Rat) / 148731098872509425777331407709640810060900120534106187314885844592773355995)
def q11EdgeS005G010082F00LogH3 : Rat := ((4062322359814816182665443918957679075960900551325 : Rat) / 28318984668212391399565451841402123077658754370319)
def q11EdgeS005G010082F00LogH4 : Rat := ((429796293552156404095676 : Rat) / 3851461264744270844573577)
def q11EdgeS005G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F00LogP1 : Rat := ((5568459075045597429169 : Rat) / 1050398526748437503065521)
def q11EdgeS005G010082F00LogP2 : Rat := ((31007736470457670461507654642896821972030561 : Rat) / 1103337064995287976606446175639043756272419001441)
def q11EdgeS005G010082F00LogP3 : Rat := ((172665311545542357552144449368086031422343775406635941404300833809 : Rat) / 1158943627577995525537647332802395922552468471694333927128980607216415761)
def q11EdgeS005G010082F00LogP4 : Rat := ((961479721021350711021274730360769855808603163559722351757019348564545108336573517974721 : Rat) / 1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481)
def q11EdgeS005G010082F00LogP5 : Rat := ((5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849 : Rat) / 1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601)
def q11EdgeS005G010082F00LogP6 : Rat := ((29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481 : Rat) / 1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121)
theorem q11EdgeS005G010082F00LogH6_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 6 0 = q11EdgeS005G010082F00LogH6 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082F00LogH5_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 5 1 = q11EdgeS005G010082F00LogH5 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1050398526748437503065521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH6)) = q11EdgeS005G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 5 0 q11EdgeS005G010082F00LogH6 q11EdgeS005G010082F00LogH5 q11EdgeS005G010082F00LogH6_exact hBridge32
theorem q11EdgeS005G010082F00LogH4_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 4 2 = q11EdgeS005G010082F00LogH4 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH4 = N3.frac (429796293552156404095676) (3851461264744270844573577) := by simp only [q11EdgeS005G010082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11554383794232812533720731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (1 : Int) * (11554383794232812533720731 : Int) = (5568459075045597429169 : Int) * 1050398526748437503065521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH5) = N3.frac (5568459075045597429169) (11554383794232812533720731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11554383794232812533720731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3851461264744270844573577 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11554383794232812533720731 + (5568459075045597429169 : Int) * 9) * (3851461264744270844573577 : Int) = (429796293552156404095676 : Int) * 9 * 11554383794232812533720731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH5)) = N3.frac (429796293552156404095676) (3851461264744270844573577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3851461264744270844573577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3851461264744270844573577 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (429796293552156404095676 : Int) * 3851461264744270844573577 = (429796293552156404095676 : Int) * 3851461264744270844573577 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH5)) = q11EdgeS005G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 4 1 q11EdgeS005G010082F00LogH5 q11EdgeS005G010082F00LogH4 q11EdgeS005G010082F00LogH5_exact hBridge32
theorem q11EdgeS005G010082F00LogH3_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 3 3 = q11EdgeS005G010082F00LogH3 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH3 = N3.frac (4062322359814816182665443918957679075960900551325) (28318984668212391399565451841402123077658754370319) := by simp only [q11EdgeS005G010082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH4 = N3.frac (429796293552156404095676) (3851461264744270844573577) := by simp only [q11EdgeS005G010082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3851461264744270844573577 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4045569238316055914223635977343160439665536338617 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (429796293552156404095676 : Int) * (4045569238316055914223635977343160439665536338617 : Int) = (2393303071251466920258277373502662327909173244 : Int) * 1050398526748437503065521 * 3851461264744270844573577 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH4) = N3.frac (2393303071251466920258277373502662327909173244) (4045569238316055914223635977343160439665536338617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4045569238316055914223635977343160439665536338617 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28318984668212391399565451841402123077658754370319 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4045569238316055914223635977343160439665536338617 + (2393303071251466920258277373502662327909173244 : Int) * 7) * (28318984668212391399565451841402123077658754370319 : Int) = (4062322359814816182665443918957679075960900551325 : Int) * 7 * 4045569238316055914223635977343160439665536338617 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH4)) = N3.frac (4062322359814816182665443918957679075960900551325) (28318984668212391399565451841402123077658754370319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28318984668212391399565451841402123077658754370319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28318984668212391399565451841402123077658754370319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4062322359814816182665443918957679075960900551325 : Int) * 28318984668212391399565451841402123077658754370319 = (4062322359814816182665443918957679075960900551325 : Int) * 28318984668212391399565451841402123077658754370319 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH4)) = q11EdgeS005G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 3 2 q11EdgeS005G010082F00LogH4 q11EdgeS005G010082F00LogH3 q11EdgeS005G010082F00LogH4_exact hBridge32
theorem q11EdgeS005G010082F00LogH2_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 2 4 = q11EdgeS005G010082F00LogH2 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH2 = N3.frac (29859324153553242455205699291389508487860977634662102263266556392237665824) (148731098872509425777331407709640810060900120534106187314885844592773355995) := by simp only [q11EdgeS005G010082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH3 = N3.frac (4062322359814816182665443918957679075960900551325) (28318984668212391399565451841402123077658754370319) := by simp only [q11EdgeS005G010082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28318984668212391399565451841402123077658754370319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29746219774501885155466281541928162012180024106821237462977168918554671199 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (4062322359814816182665443918957679075960900551325 : Int) * (29746219774501885155466281541928162012180024106821237462977168918554671199 : Int) = (22620875810271459947883549892269295136190705568172960057877494736598925 : Int) * 1050398526748437503065521 * 28318984668212391399565451841402123077658754370319 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH3) = N3.frac (22620875810271459947883549892269295136190705568172960057877494736598925) (29746219774501885155466281541928162012180024106821237462977168918554671199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29746219774501885155466281541928162012180024106821237462977168918554671199 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (148731098872509425777331407709640810060900120534106187314885844592773355995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29746219774501885155466281541928162012180024106821237462977168918554671199 + (22620875810271459947883549892269295136190705568172960057877494736598925 : Int) * 5) * (148731098872509425777331407709640810060900120534106187314885844592773355995 : Int) = (29859324153553242455205699291389508487860977634662102263266556392237665824 : Int) * 5 * 29746219774501885155466281541928162012180024106821237462977168918554671199 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH3)) = N3.frac (29859324153553242455205699291389508487860977634662102263266556392237665824) (148731098872509425777331407709640810060900120534106187314885844592773355995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148731098872509425777331407709640810060900120534106187314885844592773355995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (148731098872509425777331407709640810060900120534106187314885844592773355995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29859324153553242455205699291389508487860977634662102263266556392237665824 : Int) * 148731098872509425777331407709640810060900120534106187314885844592773355995 = (29859324153553242455205699291389508487860977634662102263266556392237665824 : Int) * 148731098872509425777331407709640810060900120534106187314885844592773355995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH3)) = q11EdgeS005G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 2 3 q11EdgeS005G010082F00LogH3 q11EdgeS005G010082F00LogH2 q11EdgeS005G010082F00LogH3_exact hBridge32
theorem q11EdgeS005G010082F00LogH1_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 1 5 = q11EdgeS005G010082F00LogH1 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH1 = N3.frac (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721) (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395) := by simp only [q11EdgeS005G010082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH2 = N3.frac (29859324153553242455205699291389508487860977634662102263266556392237665824) (148731098872509425777331407709640810060900120534106187314885844592773355995) := by simp only [q11EdgeS005G010082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (148731098872509425777331407709640810060900120534106187314885844592773355995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (29859324153553242455205699291389508487860977634662102263266556392237665824 : Int) * (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) = (166270424557581754863491312063380503427783234852971183130480293453553021210131753948823732020256 : Int) * 1050398526748437503065521 * 148731098872509425777331407709640810060900120534106187314885844592773355995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH2) = N3.frac (166270424557581754863491312063380503427783234852971183130480293453553021210131753948823732020256) (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 + (166270424557581754863491312063380503427783234852971183130480293453553021210131753948823732020256 : Int) * 3) * (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) = (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721 : Int) * 3 * 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH2)) = N3.frac (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721) (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721 : Int) * 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 = (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721 : Int) * 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH2)) = q11EdgeS005G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 1 4 q11EdgeS005G010082F00LogH2 q11EdgeS005G010082F00LogH1 q11EdgeS005G010082F00LogH2_exact hBridge32
theorem q11EdgeS005G010082F00LogH0_exact : hsum (q11EdgeS005G010082F00LogY ^ 2) 0 6 = q11EdgeS005G010082F00LogH0 := by
  have hBridge1 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge8 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082F00LogH0 = N3.frac (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644) (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795) := by simp only [q11EdgeS005G010082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082F00LogH1 = N3.frac (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721) (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395) := by simp only [q11EdgeS005G010082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5568459075045597429169 : Int) * (52241912803677613430179289703292442421244618206742375031124375955731156736323878820412484913069721 : Int) * (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) = (290906953449379396798342508806446421668711175217640516768622321988115485891700863255617162131440771562355052725656091849 : Int) * 1050398526748437503065521 * 156226927137360095025947395173687185753450504915668211543981686986832811145341241199390983543148395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH1) = N3.frac (290906953449379396798342508806446421668711175217640516768622321988115485891700863255617162131440771562355052725656091849) (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 + (290906953449379396798342508806446421668711175217640516768622321988115485891700863255617162131440771562355052725656091849 : Int) * 1) * (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) = (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644 : Int) * 1 * 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH1)) = N3.frac (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644) (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644 : Int) * 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 = (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644 : Int) * 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082F00LogY ^ 2) * q11EdgeS005G010082F00LogH1)) = q11EdgeS005G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 0 5 q11EdgeS005G010082F00LogH1 q11EdgeS005G010082F00LogH0 q11EdgeS005G010082F00LogH1_exact hBridge32
theorem q11EdgeS005G010082F00LogP0_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F00LogP0 := by
  have hBridge1 : q11EdgeS005G010082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082F00LogP1_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F00LogP1 := by
  have hBridge1 : q11EdgeS005G010082F00LogP1 = N3.frac (5568459075045597429169) (1050398526748437503065521) := by simp only [q11EdgeS005G010082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5568459075045597429169 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP0 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5568459075045597429169 : Int) * 1050398526748437503065521 = (5568459075045597429169 : Int) * 1050398526748437503065521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP0 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 0 q11EdgeS005G010082F00LogP0 q11EdgeS005G010082F00LogP1 q11EdgeS005G010082F00LogP0_exact hBridge19
theorem q11EdgeS005G010082F00LogP2_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F00LogP2 := by
  have hBridge1 : q11EdgeS005G010082F00LogP2 = N3.frac (31007736470457670461507654642896821972030561) (1103337064995287976606446175639043756272419001441) := by simp only [q11EdgeS005G010082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP1 = N3.frac (5568459075045597429169) (1050398526748437503065521) := by simp only [q11EdgeS005G010082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1103337064995287976606446175639043756272419001441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5568459075045597429169 : Int) * (5568459075045597429169 : Int) * (1103337064995287976606446175639043756272419001441 : Int) = (31007736470457670461507654642896821972030561 : Int) * 1050398526748437503065521 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP1 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (31007736470457670461507654642896821972030561) (1103337064995287976606446175639043756272419001441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1103337064995287976606446175639043756272419001441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1103337064995287976606446175639043756272419001441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31007736470457670461507654642896821972030561 : Int) * 1103337064995287976606446175639043756272419001441 = (31007736470457670461507654642896821972030561 : Int) * 1103337064995287976606446175639043756272419001441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP1 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 1 q11EdgeS005G010082F00LogP1 q11EdgeS005G010082F00LogP2 q11EdgeS005G010082F00LogP1_exact hBridge19
theorem q11EdgeS005G010082F00LogP3_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F00LogP3 := by
  have hBridge1 : q11EdgeS005G010082F00LogP3 = N3.frac (172665311545542357552144449368086031422343775406635941404300833809) (1158943627577995525537647332802395922552468471694333927128980607216415761) := by simp only [q11EdgeS005G010082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP2 = N3.frac (31007736470457670461507654642896821972030561) (1103337064995287976606446175639043756272419001441) := by simp only [q11EdgeS005G010082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1103337064995287976606446175639043756272419001441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1158943627577995525537647332802395922552468471694333927128980607216415761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31007736470457670461507654642896821972030561 : Int) * (5568459075045597429169 : Int) * (1158943627577995525537647332802395922552468471694333927128980607216415761 : Int) = (172665311545542357552144449368086031422343775406635941404300833809 : Int) * 1103337064995287976606446175639043756272419001441 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP2 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (172665311545542357552144449368086031422343775406635941404300833809) (1158943627577995525537647332802395922552468471694333927128980607216415761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1158943627577995525537647332802395922552468471694333927128980607216415761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1158943627577995525537647332802395922552468471694333927128980607216415761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172665311545542357552144449368086031422343775406635941404300833809 : Int) * 1158943627577995525537647332802395922552468471694333927128980607216415761 = (172665311545542357552144449368086031422343775406635941404300833809 : Int) * 1158943627577995525537647332802395922552468471694333927128980607216415761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP2 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 2 q11EdgeS005G010082F00LogP2 q11EdgeS005G010082F00LogP3 q11EdgeS005G010082F00LogP2_exact hBridge19
theorem q11EdgeS005G010082F00LogP4_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F00LogP4 := by
  have hBridge1 : q11EdgeS005G010082F00LogP4 = N3.frac (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721) (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481) := by simp only [q11EdgeS005G010082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP3 = N3.frac (172665311545542357552144449368086031422343775406635941404300833809) (1158943627577995525537647332802395922552468471694333927128980607216415761) := by simp only [q11EdgeS005G010082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1158943627577995525537647332802395922552468471694333927128980607216415761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (172665311545542357552144449368086031422343775406635941404300833809 : Int) * (5568459075045597429169 : Int) * (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 : Int) = (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721 : Int) * 1158943627577995525537647332802395922552468471694333927128980607216415761 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP3 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721) (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721 : Int) * 1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 = (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721 : Int) * 1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP3 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 3 q11EdgeS005G010082F00LogP3 q11EdgeS005G010082F00LogP4 q11EdgeS005G010082F00LogP3_exact hBridge19
theorem q11EdgeS005G010082F00LogP5_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F00LogP5 := by
  have hBridge1 : q11EdgeS005G010082F00LogP5 = N3.frac (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849) (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601) := by simp only [q11EdgeS005G010082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP4 = N3.frac (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721) (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481) := by simp only [q11EdgeS005G010082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (961479721021350711021274730360769855808603163559722351757019348564545108336573517974721 : Int) * (5568459075045597429169 : Int) * (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 : Int) = (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849 : Int) * 1217352678992416324877512170184575473403510427914297752290766392105190736197464217138111560076481 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP4 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849) (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849 : Int) * 1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 = (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849 : Int) * 1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP4 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 4 q11EdgeS005G010082F00LogP4 q11EdgeS005G010082F00LogP5 q11EdgeS005G010082F00LogP4_exact hBridge19
theorem q11EdgeS005G010082F00LogP6_exact : (q11EdgeS005G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F00LogP6 := by
  have hBridge1 : q11EdgeS005G010082F00LogP6 = N3.frac (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481) (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121) := by simp only [q11EdgeS005G010082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082F00LogP5 = N3.frac (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849) (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601) := by simp only [q11EdgeS005G010082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge10 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge9.trans hBridge8
  have hInt11 : (1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5353960477993649639020820709728107289733572526514388360092960348300376224208385327973093115441088489130036849 : Int) * (5568459075045597429169 : Int) * (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 : Int) = (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481 : Int) * 1278705460546897672244882709116963324726153748038637439026844056148016817742042431335102356960988164797188136194714111601 * 1050398526748437503065521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082F00LogP5 * (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481) (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481 : Int) * 1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 = (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481 : Int) * 1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082F00LogP5 * (q11EdgeS005G010082F00LogY ^ 2)) = q11EdgeS005G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00LogY ^ 2) 5 q11EdgeS005G010082F00LogP5 q11EdgeS005G010082F00LogP6 q11EdgeS005G010082F00LogP5_exact hBridge19
def q11EdgeS005G010082F00LogPositive : QI := ⟨((85240766335 : Rat) / 68719476736), ((681926130681 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082F00LogPositive_exact : logPos q11EdgeS005G010082F00LogArgument q11EdgeS005G010082F00LogK = q11EdgeS005G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082F00LogArgument q11EdgeS005G010082F00LogK q11EdgeS005G010082F00LogDown q11EdgeS005G010082F00LogUp q11EdgeS005G010082F00LogY q11EdgeS005G010082F00LogH0 q11EdgeS005G010082F00LogP6 q11EdgeS005G010082F00LogPositive
    q11EdgeS005G010082F00LogDown_exact q11EdgeS005G010082F00LogUp_exact q11EdgeS005G010082F00LogY_exact q11EdgeS005G010082F00LogH0_exact q11EdgeS005G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00LogDown = N3.frac (475133705401) (549755813888) := by simp only [q11EdgeS005G010082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F00LogUp = N3.frac (950267410803) (1099511627776) := by simp only [q11EdgeS005G010082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F00LogY = N3.frac (-74622108487) (1024889519289) := by simp only [q11EdgeS005G010082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082F00LogH0 = N3.frac (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644) (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795) := by simp only [q11EdgeS005G010082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F00LogP6 = N3.frac (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481) (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121) := by simp only [q11EdgeS005G010082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (475133705401 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1024889519289 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-74622108487 : Int) * 1 < (0 : Int) * 1024889519289 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082F00LogY) = N3.frac (74622108487) (1024889519289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74622108487) (1024889519289))
  have hInt18 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-74622108487 : Int) * (164391441056967914001558290178816739761525108840176111858546942860983607096120479551260419638791588587201499197713967080644 : Int) * (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) = (-12267235948887325625902369016777889383776173180446104563294337168354508888255285461896620111875051277137221332860855113886963245825628 : Int) * 1024889519289 * 164100534103518534604759947670010293339856397664958471341778320538995491610228778688004802476660147815639144144988310988795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0) = N3.frac (-12267235948887325625902369016777889383776173180446104563294337168354508888255285461896620111875051277137221332860855113886963245825628) (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12267235948887325625902369016777889383776173180446104563294337168354508888255285461896620111875051277137221332860855113886963245825628 : Int) * (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) = (-24534471897774651251804738033555778767552346360892209126588674336709017776510570923793240223750102554274442665721710227773926491651256 : Int) * 1 * 168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) = N3.frac (-24534471897774651251804738033555778767552346360892209126588674336709017776510570923793240223750102554274442665721710227773926491651256) (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1376580697997586080090586304220412108065483012770991599659540268972593838355049694249271507545563933237300711303370659484203701468534565128792072683164234969 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74622108487 : Int) * (29813309811119202958444904017680474110918641948831783115993077092817087637344569945068015227586063772843359119473822756652637448481 : Int) * (1376580697997586080090586304220412108065483012770991599659540268972593838355049694249271507545563933237300711303370659484203701468534565128792072683164234969 : Int) = (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 1024889519289 * 1343150331903643590846823077391310739610943576273833380977723143122543582175743372979582273154717134243215399207415847437562215483129635609209121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) = N3.frac (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247) (1376580697997586080090586304220412108065483012770991599659540268972593838355049694249271507545563933237300711303370659484203701468534565128792072683164234969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1024889519289 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-74622108487 : Int) * (-74622108487 : Int) * (1050398526748437503065521 : Int) = (5568459075045597429169 : Int) * 1024889519289 * 1024889519289 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) = N3.frac (5568459075045597429169) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082F00LogY ^ 2) = (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogY) := pow_two q11EdgeS005G010082F00LogY
  have hBridge39 : (q11EdgeS005G010082F00LogY ^ 2) = N3.frac (5568459075045597429169) (1050398526748437503065521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1050398526748437503065521 - (5568459075045597429169 : Int) * 1) * (1050398526748437503065521 : Int) = (1044830067673391905636352 : Int) * 1 * 1050398526748437503065521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2)) = N3.frac (1044830067673391905636352) (1050398526748437503065521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1376580697997586080090586304220412108065483012770991599659540268972593838355049694249271507545563933237300711303370659484203701468534565128792072683164234969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1050398526748437503065521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1369283055164797649943255450486501386204513970111145248114419100766798698831566916455026042239483530552491159752387135509545472390819728161452104677775638528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1044830067673391905636352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 1050398526748437503065521 * (1369283055164797649943255450486501386204513970111145248114419100766798698831566916455026042239483530552491159752387135509545472390819728161452104677775638528 : Int) = (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 1376580697997586080090586304220412108065483012770991599659540268972593838355049694249271507545563933237300711303370659484203701468534565128792072683164234969 * (1044830067673391905636352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))) = N3.frac (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247) (1369283055164797649943255450486501386204513970111145248114419100766798698831566916455026042239483530552491159752387135509545472390819728161452104677775638528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1369283055164797649943255450486501386204513970111145248114419100766798698831566916455026042239483530552491159752387135509545472390819728161452104677775638528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * (684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 : Int) = (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 1 * 1369283055164797649943255450486501386204513970111145248114419100766798698831566916455026042239483530552491159752387135509545472390819728161452104677775638528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2)))) = N3.frac (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247) (684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G010082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G010082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G010082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((950267410803 : Int) * 549755813888 - (475133705401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (950267410802 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (475133705401 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (950267410802 : Int) = (1 : Int) * 1099511627776 * (475133705401 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) / q11EdgeS005G010082F00LogDown) = N3.frac (1) (950267410802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24534471897774651251804738033555778767552346360892209126588674336709017776510570923793240223750102554274442665721710227773926491651256 : Int) * 684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 - (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755) * (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) = (-38451530899925087726858210881437672833741597446126694540294957032537613528886546814091493051894314869545450386638301571913769787134100009149699579248223012263 : Int) * 168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 * 684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) = N3.frac (-38451530899925087726858210881437672833741597446126694540294957032537613528886546814091493051894314869545450386638301571913769787134100009149699579248223012263) (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-38451530899925087726858210881437672833741597446126694540294957032537613528886546814091493051894314869545450386638301571913769787134100009149699579248223012263 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) * (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Int) = (31181108893807422556987305040793373362856132642189701899662906896832264377178255619846991065930954501244138537480797380451258307939139411433119468929211436496364503380136201 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogK : Rat) * L2.lo)) = N3.frac (31181108893807422556987305040793373362856132642189701899662906896832264377178255619846991065930954501244138537480797380451258307939139411433119468929211436496364503380136201) (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24534471897774651251804738033555778767552346360892209126588674336709017776510570923793240223750102554274442665721710227773926491651256 : Int) * 684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 + (2224732039081878642054046980419654505206565770736434422595290303561151282121313011041225062906695245986417668670876396103542512655228055358247 : Int) * 168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755) * (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) = (-38451530899923374683188117834883291217566674312157685484651489978032215155352804727604259640875813126247012231298892030308893212309100281414955053645597162073 : Int) * 168184917512423261494574134378757645142767301707130509773623465759612844775345605544862810120827615536994085839048448967830143815366755 * 684641527582398824971627725243250693102256985055572624057209550383399349415783458227513021119741765276245579876193567754772736195409864080726052338887819264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) = N3.frac (-38451530899923374683188117834883291217566674312157685484651489978032215155352804727604259640875813126247012231298892030308893212309100281414955053645597162073) (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (950267410802 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38451530899923374683188117834883291217566674312157685484651489978032215155352804727604259640875813126247012231298892030308893212309100281414955053645597162073 : Int) * 950267410802 + (1 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) * (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) = (-38451530899645992774555932651461012053942633340766392500931698422391311034192210948686512245197412346621177063099832416808427366007779798687283933656869681753 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 * 950267410802 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) / q11EdgeS005G010082F00LogDown)) = N3.frac (-38451530899645992774555932651461012053942633340766392500931698422391311034192210948686512245197412346621177063099832416808427366007779798687283933656869681753) (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38451530899645992774555932651461012053942633340766392500931698422391311034192210948686512245197412346621177063099832416808427366007779798687283933656869681753 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640) * (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Int) = (31181108893834039125822511282993758253891891371532887808271533881298730652891068732029627165340730786964912077004939675751556189793291066404584641931627944775417148138450679 : Int) * 263586988119223547614076674218651516844368939246395460262025676897608749525076631417592513131100579631354548252334523585587503435232797671079530150471810416640 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) / q11EdgeS005G010082F00LogDown)) + ((q11EdgeS005G010082F00LogK : Rat) * L2.hi)) = N3.frac (31181108893834039125822511282993758253891891371532887808271533881298730652891068732029627165340730786964912077004939675751556189793291066404584641931627944775417148138450679) (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1363852261360 : Int) * 25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 ≤ (31181108893807422556987305040793373362856132642189701899662906896832264377178255619846991065930954501244138537480797380451258307939139411433119468929211436496364503380136201 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (31181108893807422556987305040793373362856132642189701899662906896832264377178255619846991065930954501244138537480797380451258307939139411433119468929211436496364503380136201 : Int) * 1099511627776 < ((1363852261360 : Int)+1) * 25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogK : Rat) * L2.lo))) = N3.frac (1363852261360) 1099511627776 := root129_rdn_cert (1363852261360 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1363852261362 : Int)-1) * 25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 < (31181108893834039125822511282993758253891891371532887808271533881298730652891068732029627165340730786964912077004939675751556189793291066404584641931627944775417148138450679 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (31181108893834039125822511282993758253891891371532887808271533881298730652891068732029627165340730786964912077004939675751556189793291066404584641931627944775417148138450679 : Int) * 1099511627776 ≤ (1363852261362 : Int) * 25137614070818285714538257047524596867024320530547662759974067392121195747859633580931903184042032206664519143327190741118193000338821189029648795172864000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) / q11EdgeS005G010082F00LogDown)) + ((q11EdgeS005G010082F00LogK : Rat) * L2.hi))) = N3.frac (1363852261362) 1099511627776 := root129_rup_cert (1363852261362 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082F00LogPositive.lo = N3.frac (85240766335) (68719476736) := by simp only [q11EdgeS005G010082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082F00LogPositive.hi = N3.frac (681926130681) (549755813888) := by simp only [q11EdgeS005G010082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1363852261360 : Int) * 68719476736 = (85240766335 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogK : Rat) * L2.lo))) = q11EdgeS005G010082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1363852261362 : Int) * 549755813888 = (681926130681 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082F00LogY * q11EdgeS005G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082F00LogY) * q11EdgeS005G010082F00LogP6) / ((1 : Rat) - (q11EdgeS005G010082F00LogY ^ 2))))) + ((q11EdgeS005G010082F00LogUp - q11EdgeS005G010082F00LogDown) / q11EdgeS005G010082F00LogDown)) + ((q11EdgeS005G010082F00LogK : Rat) * L2.hi))) = q11EdgeS005G010082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082F00LogValue : QI := ⟨((85240766335 : Rat) / 68719476736), ((681926130681 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082F00LogValue_exact : logI q11EdgeS005G010082F00LogArgument = q11EdgeS005G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082F00LogArgument q11EdgeS005G010082F00LogK q11EdgeS005G010082F00LogPositive q11EdgeS005G010082F00LogValue q11EdgeS005G010082F00LogK_exact q11EdgeS005G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00LogArgument = N3.frac (448872848330474080956635232452723400941415961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (448872848330474080956635232452723400941415961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F00LogPositive.lo = N3.frac (85240766335) (68719476736) := by simp only [q11EdgeS005G010082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082F00LogPositive.hi = N3.frac (681926130681) (549755813888) := by simp only [q11EdgeS005G010082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082F00LogValue.lo = N3.frac (85240766335) (68719476736) := by simp only [q11EdgeS005G010082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082F00LogValue.hi = N3.frac (681926130681) (549755813888) := by simp only [q11EdgeS005G010082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (85240766335 : Int) * 68719476736 = (85240766335 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082F00LogPositive.lo = q11EdgeS005G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (681926130681 : Int) * 549755813888 = (681926130681 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082F00LogPositive.hi = q11EdgeS005G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082F00AtanMagnitude : Rat := ((16768919039138590763781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082F00AtanReduced : Rat := ((12948984616150000000000 : Rat) / 16768919039138590763781)
def q11EdgeS005G010082F00AtanRatio : Rat := ((1489181347184227708657 : Rat) / 105922630005004363055124)
def q11EdgeS005G010082F00AtanDown : Rat := ((7729095317 : Rat) / 549755813888)
def q11EdgeS005G010082F00AtanUp : Rat := ((15458190635 : Rat) / 1099511627776)
def q11EdgeS005G010082F00AtanIndex : Nat := 3
theorem q11EdgeS005G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082F00AtanArgument = q11EdgeS005G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082F00AtanArgument = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (16768919039138590763781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082F00AtanMagnitude = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16768919039138590763781 : Int) * 12948984616150000000000 = (16768919039138590763781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082F00AtanArgument = q11EdgeS005G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082F00AtanMagnitude = q11EdgeS005G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G010082F00AtanMagnitude = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12948984616150000000000 < (16768919039138590763781 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12948984616150000000000 * (16768919039138590763781 : Int) = (12948984616150000000000 : Int) * 1 * (16768919039138590763781 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G010082F00AtanMagnitude) = N3.frac (12948984616150000000000) (16768919039138590763781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G010082F00AtanReduced = N3.frac (12948984616150000000000) (16768919039138590763781) := by simp only [q11EdgeS005G010082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12948984616150000000000 : Int) * 16768919039138590763781 = (12948984616150000000000 : Int) * 16768919039138590763781 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G010082F00AtanMagnitude) = q11EdgeS005G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G010082F00AtanIndex_exact : atIdx q11EdgeS005G010082F00AtanReduced = q11EdgeS005G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G010082F00AtanReduced = N3.frac (12948984616150000000000) (16768919039138590763781) := by simp only [q11EdgeS005G010082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (16768919039138590763781 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 16768919039138590763781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (16768919039138590763781 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 16768919039138590763781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (16768919039138590763781 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 16768919039138590763781 ≤ (12948984616150000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G010082F00AtanIndex]
theorem q11EdgeS005G010082F00AtanRatio_exact : (q11EdgeS005G010082F00AtanReduced - (q11EdgeS005G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082F00AtanReduced * ((q11EdgeS005G010082F00AtanIndex : Rat) / 4)) = q11EdgeS005G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G010082F00AtanReduced = N3.frac (12948984616150000000000) (16768919039138590763781) := by simp only [q11EdgeS005G010082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G010082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67075676156554363055124 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12948984616150000000000 : Int) * 4 - (3 : Int) * 16768919039138590763781) * (67075676156554363055124 : Int) = (1489181347184227708657 : Int) * 16768919039138590763781 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082F00AtanReduced - ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1489181347184227708657) (67075676156554363055124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (16768919039138590763781 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5589639679712863587927 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12948984616150000000000 : Int) * (3 : Int) * (5589639679712863587927 : Int) = (3237246154037500000000 : Int) * 16768919039138590763781 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082F00AtanReduced * ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3237246154037500000000) (5589639679712863587927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5589639679712863587927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5589639679712863587927 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5589639679712863587927 + (3237246154037500000000 : Int) * 1) * (5589639679712863587927 : Int) = (8826885833750363587927 : Int) * 1 * 5589639679712863587927 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082F00AtanReduced * ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8826885833750363587927) (5589639679712863587927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67075676156554363055124 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5589639679712863587927 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105922630005004363055124 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8826885833750363587927 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1489181347184227708657 : Int) * 5589639679712863587927 * (105922630005004363055124 : Int) = (1489181347184227708657 : Int) * 67075676156554363055124 * (8826885833750363587927 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082F00AtanReduced - ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F00AtanReduced * ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1489181347184227708657) (105922630005004363055124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082F00AtanRatio = N3.frac (1489181347184227708657) (105922630005004363055124) := by simp only [q11EdgeS005G010082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (105922630005004363055124 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (105922630005004363055124 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1489181347184227708657 : Int) * 105922630005004363055124 = (1489181347184227708657 : Int) * 105922630005004363055124 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082F00AtanReduced - ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082F00AtanReduced * ((q11EdgeS005G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082F00AtanDown_exact : rdn q11EdgeS005G010082F00AtanRatio = q11EdgeS005G010082F00AtanDown := by
  have hBridge1 : q11EdgeS005G010082F00AtanRatio = N3.frac (1489181347184227708657) (105922630005004363055124) := by simp only [q11EdgeS005G010082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105922630005004363055124 : Nat) := by decide +kernel
  have hInt3 : (15458190634 : Int) * 105922630005004363055124 ≤ (1489181347184227708657 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1489181347184227708657 : Int) * 1099511627776 < ((15458190634 : Int)+1) * 105922630005004363055124 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082F00AtanRatio) = N3.frac (15458190634) 1099511627776 := root129_rdn_cert (15458190634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15458190634 : Int) * 549755813888 = (7729095317 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082F00AtanRatio) = q11EdgeS005G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082F00AtanUp_exact : rup q11EdgeS005G010082F00AtanRatio = q11EdgeS005G010082F00AtanUp := by
  have hBridge1 : q11EdgeS005G010082F00AtanRatio = N3.frac (1489181347184227708657) (105922630005004363055124) := by simp only [q11EdgeS005G010082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105922630005004363055124 : Nat) := by decide +kernel
  have hInt3 : ((15458190635 : Int)-1) * 105922630005004363055124 < (1489181347184227708657 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1489181347184227708657 : Int) * 1099511627776 ≤ (15458190635 : Int) * 105922630005004363055124 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082F00AtanRatio) = N3.frac (15458190635) 1099511627776 := root129_rup_cert (15458190635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082F00AtanUp = N3.frac (15458190635) (1099511627776) := by simp only [q11EdgeS005G010082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15458190635 : Int) * 1099511627776 = (15458190635 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082F00AtanRatio) = q11EdgeS005G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082F00AtanH0 : Rat := ((8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G010082F00AtanH1 : Rat := ((9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G010082F00AtanH2 : Rat := ((19128940181115710116404752704392946892294065096403545311786545446917129037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G010082F00AtanH3 : Rat := ((9041651372430963042637273898340617931230090343055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G010082F00AtanH4 : Rat := ((3324008353710456788467583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082F00AtanP1 : Rat := ((59738914419271330489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G010082F00AtanP2 : Rat := ((3568737895993024085284346462016260979121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G010082F00AtanP3 : Rat := ((213192527753537696250239948940383828247662856863115519720169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G010082F00AtanP4 : Rat := ((12735890170296716393590014972568030320412055518876835206333688859245973597932641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G010082F00AtanP5 : Rat := ((760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G010082F00AtanP6 : Rat := ((45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G010082F00AtanH6_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 6 0 = q11EdgeS005G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082F00AtanH5_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 5 1 = q11EdgeS005G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-59738914419271330489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH6)) = q11EdgeS005G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 5 0 q11EdgeS005G010082F00AtanH6 q11EdgeS005G010082F00AtanH5 q11EdgeS005G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b421271149d06c4c : q11EdgeS005G010082F00AtanH4 = N3.frac (3324008353710456788467583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanH4_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 4 2 = q11EdgeS005G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH4 = N3.frac (3324008353710456788467583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b421271149d06c4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59738914419271330489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-59738914419271330489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH5) = N3.frac (-59738914419271330489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-59738914419271330489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324008353710456788467583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH5)) = N3.frac (3324008353710456788467583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324008353710456788467583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324008353710456788467583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH5)) = q11EdgeS005G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 4 1 q11EdgeS005G010082F00AtanH5 q11EdgeS005G010082F00AtanH4 q11EdgeS005G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23bd4581054d1e67 : q11EdgeS005G010082F00AtanH3 = N3.frac (9041651372430963042637273898340617931230090343055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanH3_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 3 3 = q11EdgeS005G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH3 = N3.frac (9041651372430963042637273898340617931230090343055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23bd4581054d1e67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH4 = N3.frac (3324008353710456788467583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b421271149d06c4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-59738914419271330489 : Int) * (3324008353710456788467583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-198572650571251964003714870197607555856038087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH4) = N3.frac (-198572650571251964003714870197607555856038087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-198572650571251964003714870197607555856038087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041651372430963042637273898340617931230090343055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH4)) = N3.frac (9041651372430963042637273898340617931230090343055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041651372430963042637273898340617931230090343055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041651372430963042637273898340617931230090343055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH4)) = q11EdgeS005G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 3 2 q11EdgeS005G010082F00AtanH4 q11EdgeS005G010082F00AtanH3 q11EdgeS005G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f985363aaf6dbe00 : q11EdgeS005G010082F00AtanH2 = N3.frac (19128940181115710116404752704392946892294065096403545311786545446917129037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanH2_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 2 4 = q11EdgeS005G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH2 = N3.frac (19128940181115710116404752704392946892294065096403545311786545446917129037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f985363aaf6dbe00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH3 = N3.frac (9041651372430963042637273898340617931230090343055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23bd4581054d1e67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-59738914419271330489 : Int) * (9041651372430963042637273898340617931230090343055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-540138437546540472878109167793532380081794890553243824794340290903895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH3) = N3.frac (-540138437546540472878109167793532380081794890553243824794340290903895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-540138437546540472878109167793532380081794890553243824794340290903895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128940181115710116404752704392946892294065096403545311786545446917129037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH3)) = N3.frac (19128940181115710116404752704392946892294065096403545311786545446917129037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128940181115710116404752704392946892294065096403545311786545446917129037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128940181115710116404752704392946892294065096403545311786545446917129037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH3)) = q11EdgeS005G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 2 3 q11EdgeS005G010082F00AtanH3 q11EdgeS005G010082F00AtanH2 q11EdgeS005G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b188af1a702643f2 : q11EdgeS005G010082F00AtanH1 = N3.frac (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanH1_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 1 5 = q11EdgeS005G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH1 = N3.frac (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b188af1a702643f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH2 = N3.frac (19128940181115710116404752704392946892294065096403545311786545446917129037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f985363aaf6dbe00
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-59738914419271330489 : Int) * (19128940181115710116404752704392946892294065096403545311786545446917129037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1142742120411032031273709923964055408219174176104103557083410116539817179766255632667085309093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH2) = N3.frac (-1142742120411032031273709923964055408219174176104103557083410116539817179766255632667085309093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1142742120411032031273709923964055408219174176104103557083410116539817179766255632667085309093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH2)) = N3.frac (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH2)) = q11EdgeS005G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 1 4 q11EdgeS005G010082F00AtanH2 q11EdgeS005G010082F00AtanH1 q11EdgeS005G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d6b86c46eded388 : q11EdgeS005G010082F00AtanH0 = N3.frac (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanH0_exact : hsum (-q11EdgeS005G010082F00AtanDown ^ 2) 0 6 = q11EdgeS005G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge8 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (-59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082F00AtanH0 = N3.frac (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d6b86c46eded388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082F00AtanH1 = N3.frac (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b188af1a702643f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-59738914419271330489 : Int) * (9635830017600882503774390628458194899146951620050200385852420718925115586244608100916243892861787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-575634024780104878062449292293920380754258658272955173400166102767091259671849340107226880592236664391900205276123843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH1) = N3.frac (-575634024780104878062449292293920380754258658272955173400166102767091259671849340107226880592236664391900205276123843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-575634024780104878062449292293920380754258658272955173400166102767091259671849340107226880592236664391900205276123843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH1)) = N3.frac (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082F00AtanDown ^ 2)) * q11EdgeS005G010082F00AtanH1)) = q11EdgeS005G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082F00AtanDown ^ 2) 0 5 q11EdgeS005G010082F00AtanH1 q11EdgeS005G010082F00AtanH0 q11EdgeS005G010082F00AtanH1_exact hBridge33
theorem q11EdgeS005G010082F00AtanP0_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a23ef0cd1e698cde : q11EdgeS005G010082F00AtanP1 = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP1_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP1 = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a23ef0cd1e698cde
  have hBridge2 : q11EdgeS005G010082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP0 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59738914419271330489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (59738914419271330489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP0 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 0 q11EdgeS005G010082F00AtanP0 q11EdgeS005G010082F00AtanP1 q11EdgeS005G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9cb6bfa47bfc0187 : q11EdgeS005G010082F00AtanP2 = N3.frac (3568737895993024085284346462016260979121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP2_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP2 = N3.frac (3568737895993024085284346462016260979121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cb6bfa47bfc0187
  have hBridge2 : q11EdgeS005G010082F00AtanP1 = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a23ef0cd1e698cde
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59738914419271330489 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3568737895993024085284346462016260979121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP1 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (3568737895993024085284346462016260979121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3568737895993024085284346462016260979121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3568737895993024085284346462016260979121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP1 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 1 q11EdgeS005G010082F00AtanP1 q11EdgeS005G010082F00AtanP2 q11EdgeS005G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad0b5f54fa11af7f : q11EdgeS005G010082F00AtanP3 = N3.frac (213192527753537696250239948940383828247662856863115519720169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP3_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP3 = N3.frac (213192527753537696250239948940383828247662856863115519720169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad0b5f54fa11af7f
  have hBridge2 : q11EdgeS005G010082F00AtanP2 = N3.frac (3568737895993024085284346462016260979121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cb6bfa47bfc0187
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3568737895993024085284346462016260979121 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (213192527753537696250239948940383828247662856863115519720169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP2 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (213192527753537696250239948940383828247662856863115519720169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213192527753537696250239948940383828247662856863115519720169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (213192527753537696250239948940383828247662856863115519720169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP2 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 2 q11EdgeS005G010082F00AtanP2 q11EdgeS005G010082F00AtanP3 q11EdgeS005G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef2c95738f53a0ac : q11EdgeS005G010082F00AtanP4 = N3.frac (12735890170296716393590014972568030320412055518876835206333688859245973597932641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP4_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP4 = N3.frac (12735890170296716393590014972568030320412055518876835206333688859245973597932641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef2c95738f53a0ac
  have hBridge2 : q11EdgeS005G010082F00AtanP3 = N3.frac (213192527753537696250239948940383828247662856863115519720169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad0b5f54fa11af7f
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213192527753537696250239948940383828247662856863115519720169 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12735890170296716393590014972568030320412055518876835206333688859245973597932641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP3 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (12735890170296716393590014972568030320412055518876835206333688859245973597932641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12735890170296716393590014972568030320412055518876835206333688859245973597932641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12735890170296716393590014972568030320412055518876835206333688859245973597932641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP3 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 3 q11EdgeS005G010082F00AtanP3 q11EdgeS005G010082F00AtanP4 q11EdgeS005G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4960113f365d6e91 : q11EdgeS005G010082F00AtanP5 = N3.frac (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP5_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP5 = N3.frac (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4960113f365d6e91
  have hBridge2 : q11EdgeS005G010082F00AtanP4 = N3.frac (12735890170296716393590014972568030320412055518876835206333688859245973597932641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef2c95738f53a0ac
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12735890170296716393590014972568030320412055518876835206333688859245973597932641 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP4 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP4 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 4 q11EdgeS005G010082F00AtanP4 q11EdgeS005G010082F00AtanP5 q11EdgeS005G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ab4ec10db07ab34 : q11EdgeS005G010082F00AtanP6 = N3.frac (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanP6_exact : (q11EdgeS005G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G010082F00AtanP6 = N3.frac (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ab4ec10db07ab34
  have hBridge2 : q11EdgeS005G010082F00AtanP5 = N3.frac (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4960113f365d6e91
  have hBridge3 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7729095317 : Int) * (7729095317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (59738914419271330489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082F00AtanDown ^ 2) = (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanDown) := pow_two q11EdgeS005G010082F00AtanDown
  have hBridge10 : (q11EdgeS005G010082F00AtanDown ^ 2) = N3.frac (59738914419271330489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760828252936594511781145125953337291194517138710664127098166445946375889332584618213258731871591449 : Int) * (59738914419271330489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082F00AtanP5 * (q11EdgeS005G010082F00AtanDown ^ 2)) = N3.frac (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082F00AtanP5 * (q11EdgeS005G010082F00AtanDown ^ 2)) = q11EdgeS005G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082F00AtanDown ^ 2) 5 q11EdgeS005G010082F00AtanP5 q11EdgeS005G010082F00AtanP6 q11EdgeS005G010082F00AtanP5_exact hBridge19
def q11EdgeS005G010082F00AtanSeries : QI := ⟨((265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003 : Rat) / (45045 * 2 ^ 507)), ((265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G010082F00AtanShifted : QI := ⟨((1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082F00AtanPositive : QI := ⟨((1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082F00AtanValue : QI := ⟨((31378584447 : Rat) / 34359738368), ((502057351153 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_abda3c7848e91401 : q11EdgeS005G010082F00AtanSeries.lo = N3.frac (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2eb91d5b7df6246 : q11EdgeS005G010082F00AtanSeries.hi = N3.frac (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanSeries_exact : atser q11EdgeS005G010082F00AtanRatio = q11EdgeS005G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082F00AtanRatio q11EdgeS005G010082F00AtanDown q11EdgeS005G010082F00AtanUp q11EdgeS005G010082F00AtanH0 q11EdgeS005G010082F00AtanP6 q11EdgeS005G010082F00AtanSeries
    q11EdgeS005G010082F00AtanDown_exact q11EdgeS005G010082F00AtanUp_exact q11EdgeS005G010082F00AtanH0_exact q11EdgeS005G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00AtanDown = N3.frac (7729095317) (549755813888) := by simp only [q11EdgeS005G010082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082F00AtanUp = N3.frac (15458190635) (1099511627776) := by simp only [q11EdgeS005G010082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082F00AtanH0 = N3.frac (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d6b86c46eded388
  have hBridge7 : q11EdgeS005G010082F00AtanP6 = N3.frac (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ab4ec10db07ab34
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (7729095317 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7729095317 : Int) * (8737213260087659605236937483315553877033728721960144497910813379222764168787549575847120457802686655840885922925163392317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (67530754092173832864326882177716013104242586515950547899445783973011611636771246994585315038337641541678182084012103317017158479489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) = N3.frac (67530754092173832864326882177716013104242586515950547899445783973011611636771246994585315038337641541678182084012103317017158479489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7729095317 : Int) * (45451053889942940874513217812021686594115427229866860020735949453328242368826309773348072142475151067145441924065388561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) = N3.frac (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat)) = N3.frac (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((67530754092173832864326882177716013104242586515950547899445783973011611636771246994585315038337641541678182084012103317017158479489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) - ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat))) = N3.frac (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((67530754092173832864326882177716013104242586515950547899445783973011611636771246994585315038337641541678182084012103317017158479489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (351295527773472617710407996445497804157019228359818230319764749813268028156736417655575915807382846901941387733189264328610468837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (265328934780244478132711757799075459160841668459832655245536598718812207344571462483583788890959161624040210784915341148712457452558659916134967620391798413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) + ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat))) = N3.frac (265328934780244478132711757799075459160841668459832655245536598718812207344571462483583788890959161624040210784915341148712457452558659916134967620391798413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((15458190635 : Int) * 549755813888 - (7729095317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082F00AtanUp - q11EdgeS005G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((265328934780244478132711757799075459160841668459832655245536598718812207344571462483583788890959161624040210784915341148712457452558659916134967620391798413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) + ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F00AtanUp - q11EdgeS005G010082F00AtanDown)) = N3.frac (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G010082F00AtanSeries.lo = N3.frac (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abda3c7848e91401
  have hBridge52 : q11EdgeS005G010082F00AtanSeries.hi = N3.frac (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2eb91d5b7df6246
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) - ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat))) = q11EdgeS005G010082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanH0) + ((q11EdgeS005G010082F00AtanDown * q11EdgeS005G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G010082F00AtanUp - q11EdgeS005G010082F00AtanDown)) = q11EdgeS005G010082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef3c8d34386d9979 : q11EdgeS005G010082F00AtanShifted.lo = N3.frac (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a802b432564839c : q11EdgeS005G010082F00AtanShifted.hi = N3.frac (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanShifted_exact : atanS q11EdgeS005G010082F00AtanReduced = q11EdgeS005G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082F00AtanReduced q11EdgeS005G010082F00AtanRatio q11EdgeS005G010082F00AtanIndex q11EdgeS005G010082F00AtanSeries q11EdgeS005G010082F00AtanShifted
    q11EdgeS005G010082F00AtanIndex_exact q11EdgeS005G010082F00AtanRatio_exact q11EdgeS005G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082F00AtanSeries.lo = N3.frac (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abda3c7848e91401
  have hBridge9 : q11EdgeS005G010082F00AtanSeries.hi = N3.frac (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2eb91d5b7df6246
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (265328934780244478132709323321067988995600935332417287945753790575559673804235346513867582943524035440665857643818795985583426998741668914533170349842758003 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G010082F00AtanSeries.lo) = N3.frac (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (265328934797409903358417796625074488362017593294115565809055107689814493141241978837970549432746171928299853831899521338209986911582763195489647895247980173 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G010082F00AtanSeries.hi) = N3.frac (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082F00AtanShifted.lo = N3.frac (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef3c8d34386d9979
  have hBridge21 : q11EdgeS005G010082F00AtanShifted.hi = N3.frac (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a802b432564839c
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G010082F00AtanSeries.lo) = q11EdgeS005G010082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G010082F00AtanSeries.hi) = q11EdgeS005G010082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_98f474b2d2fec975 : q11EdgeS005G010082F00AtanPositive.lo = N3.frac (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56155cbae57face3 : q11EdgeS005G010082F00AtanPositive.hi = N3.frac (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082F00AtanPositive_exact : atanP q11EdgeS005G010082F00AtanMagnitude = q11EdgeS005G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082F00AtanMagnitude q11EdgeS005G010082F00AtanReduced q11EdgeS005G010082F00AtanShifted q11EdgeS005G010082F00AtanPositive
    q11EdgeS005G010082F00AtanReduced_exact q11EdgeS005G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00AtanMagnitude = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12948984616150000000000 < (16768919039138590763781 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G010082F00AtanShifted.lo = N3.frac (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef3c8d34386d9979
  have hBridge24 : q11EdgeS005G010082F00AtanShifted.hi = N3.frac (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a802b432564839c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1183557660293238508264210751710059161500945278193089049160002962046039375406977169227107774799936673288647693569264964340262431656374503135891084368503880230507119659917053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F00AtanShifted.hi) = N3.frac (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1183557660291601485745615813628757495401886754386700291840439483275053955124840460551473683338070260854146259285473447988013204483454617973921081046426393588255994372743427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F00AtanShifted.lo) = N3.frac (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082F00AtanPositive.lo = N3.frac (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98f474b2d2fec975
  have hBridge46 : q11EdgeS005G010082F00AtanPositive.hi = N3.frac (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56155cbae57face3
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082F00AtanShifted.hi) = q11EdgeS005G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082F00AtanShifted.lo) = q11EdgeS005G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082F00AtanValue_exact : atanI q11EdgeS005G010082F00AtanArgument = q11EdgeS005G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082F00AtanArgument q11EdgeS005G010082F00AtanMagnitude q11EdgeS005G010082F00AtanPositive q11EdgeS005G010082F00AtanValue
    q11EdgeS005G010082F00AtanMagnitude_exact q11EdgeS005G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00AtanArgument = N3.frac (16768919039138590763781) (12948984616150000000000) := by simp only [q11EdgeS005G010082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (16768919039138590763781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082F00AtanPositive.lo = N3.frac (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98f474b2d2fec975
  have hBridge10 : q11EdgeS005G010082F00AtanPositive.hi = N3.frac (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56155cbae57face3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1004114702304 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169477770134258983598647396181660691580169514066132086001931410989673868037234468723873268991506197416778742951897434794139446419200351742628336534118697478395831204708352 rfl
  have hInt13 : (1643758377116490120882880145246166236073448375851335579488407966502864085797210044226091193425147231922128286166801087223486251871424824916733887796854389318258129330823427 : Int) * 1099511627776 < ((1004114702304 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1630447522012734553202428408183563964323134208639066320275837872163284467644510713462612342688429749346669629686358710208426365606060970646131227983257302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS005G010082F00AtanPositive.lo) = N3.frac (1004114702304) 1099511627776 := root129_rdn_cert (1004114702304 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1004114702306 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169477782008746984182162780856620694954899259160863652010127651129888672273439745009707564003151611466680301520984852618863363679595911277725267098370746286329696782123007 rfl
  have hInt17 : (1643758377118127143410474709788202869856512278679550460087487963887375498110735599317490076565422370267562148508992283309552720907535990803716720179058182572453052440583933 : Int) * 1099511627776 ≤ (1004114702306 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1630447510138246552618913023508603960948404463544334754267641632023069663408305437176778047676784335296768071117271292383702448345665411111034297419005253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS005G010082F00AtanPositive.hi) = N3.frac (1004114702306) 1099511627776 := root129_rup_cert (1004114702306 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082F00AtanValue.lo = N3.frac (31378584447) (34359738368) := by simp only [q11EdgeS005G010082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082F00AtanValue.hi = N3.frac (502057351153) (549755813888) := by simp only [q11EdgeS005G010082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1004114702304 : Int) * 34359738368 = (31378584447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082F00AtanPositive.lo) = q11EdgeS005G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1004114702306 : Int) * 549755813888 = (502057351153 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082F00AtanPositive.hi) = q11EdgeS005G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082F00 : EV := ⟨⟨((526536784063 : Rat) / 1099511627776), ((526536784067 : Rat) / 1099511627776)⟩, ⟨((85240766335 : Rat) / 137438953472), ((681926130681 : Rat) / 1099511627776)⟩, ⟨((31378584447 : Rat) / 34359738368), ((502057351153 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082F00AtU_exact : edge q11EdgeS005G010082F00U q11EdgeS005G010082Y = q11EdgeS005G010082F00 := by
  refine q11Edge082_exact q11EdgeS005G010082F00U q11EdgeS005G010082Y q11EdgeS005G010082F00LogArgument q11EdgeS005G010082F00AtanArgument q11EdgeS005G010082F00LogValue q11EdgeS005G010082F00AtanValue q11EdgeS005G010082F00
    q11EdgeS005G010082F00LogArgument_exact q11EdgeS005G010082F00AtanArgument_exact q11EdgeS005G010082F00LogValue_exact q11EdgeS005G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082F00U = N3.frac (16768919039138590763781) (11394851455513409845000) := by simp only [q11EdgeS005G010082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (11394851455513409845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (16768919039138590763781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082F00LogValue.lo = N3.frac (85240766335) (68719476736) := by simp only [q11EdgeS005G010082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082F00LogValue.hi = N3.frac (681926130681) (549755813888) := by simp only [q11EdgeS005G010082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (85240766335 : Int) * (137438953472 : Int) = (85240766335 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) = N3.frac (85240766335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (681926130681 : Int) * (1099511627776 : Int) = (681926130681 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) = N3.frac (681926130681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082F00AtanValue.lo = N3.frac (31378584447) (34359738368) := by simp only [q11EdgeS005G010082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082F00AtanValue.hi = N3.frac (502057351153) (549755813888) := by simp only [q11EdgeS005G010082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((85240766335 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-52198187137 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (-52198187137) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16768919039138590763781 : Int) * (-52198187137 : Int) * (1566096459014659013559021731840000 : Int) = (-875307174090158387966300399684997 : Int) * 11394851455513409845000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (-875307174090158387966300399684997) (1566096459014659013559021731840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (611756429302601177171492864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (31378584447 : Int) * (611756429302601177171492864 : Int) = (634876261376197898467265625 : Int) * 2278970291102681969 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.lo) = N3.frac (634876261376197898467265625) (611756429302601177171492864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (611756429302601177171492864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-875307174090158387966300399684997 : Int) * 611756429302601177171492864 + (634876261376197898467265625 : Int) * 1566096459014659013559021731840000) * (1566096459014659013559021731840000 : Int) = (749976055032908232109899600315003 : Int) * 1566096459014659013559021731840000 * 611756429302601177171492864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.lo)) = N3.frac (749976055032908232109899600315003) (1566096459014659013559021731840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((681926130681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-417585497095 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (-417585497095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (192750333417188801668802674688000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (16768919039138590763781 : Int) * (-417585497095 : Int) * (192750333417188801668802674688000 : Int) = (-107730113733915356687557917026403 : Int) * 11394851455513409845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (-107730113733915356687557917026403) (192750333417188801668802674688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (502057351153 : Int) * (9788102868841618834743885824 : Int) = (10158020182039399163938984375 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.hi) = N3.frac (10158020182039399163938984375) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (192750333417188801668802674688000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2505754334423454421694434770944000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-107730113733915356687557917026403 : Int) * 9788102868841618834743885824 + (10158020182039399163938984375 : Int) * 192750333417188801668802674688000) * (2505754334423454421694434770944000 : Int) = (1199961688061186549030127078656761 : Int) * 192750333417188801668802674688000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.hi)) = N3.frac (1199961688061186549030127078656761) (2505754334423454421694434770944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1566096459014659013559021731840000 : Nat) := by decide +kernel
  have hInt79 : (526536784063 : Int) * 1566096459014659013559021731840000 ≤ (749976055032908232109899600315003 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (749976055032908232109899600315003 : Int) * 1099511627776 < ((526536784063 : Int)+1) * 1566096459014659013559021731840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.lo))) = N3.frac (526536784063) 1099511627776 := root129_rdn_cert (526536784063 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2505754334423454421694434770944000 : Nat) := by decide +kernel
  have hInt83 : ((526536784067 : Int)-1) * 2505754334423454421694434770944000 < (1199961688061186549030127078656761 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1199961688061186549030127078656761 : Int) * 1099511627776 ≤ (526536784067 : Int) * 2505754334423454421694434770944000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.hi))) = N3.frac (526536784067) 1099511627776 := root129_rup_cert (526536784067 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082F00.g.lo = N3.frac (526536784063) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (526536784063 : Int) * 1099511627776 = (526536784063 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.lo))) = q11EdgeS005G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082F00.g.hi = N3.frac (526536784067) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (526536784067 : Int) * 1099511627776 = (526536784067 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082F00AtanValue.hi))) = q11EdgeS005G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082F00.l.lo = N3.frac (85240766335) (137438953472) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (85240766335 : Int) * 137438953472 = (85240766335 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.lo) = q11EdgeS005G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082F00.l.hi = N3.frac (681926130681) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (681926130681 : Int) * 1099511627776 = (681926130681 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082F00LogValue.hi) = q11EdgeS005G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082F00.a.lo = N3.frac (31378584447) (34359738368) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (31378584447 : Int) * 34359738368 = (31378584447 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082F00AtanValue.lo = q11EdgeS005G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082F00.a.hi = N3.frac (502057351153) (549755813888) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (502057351153 : Int) * 549755813888 = (502057351153 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082F00AtanValue.hi = q11EdgeS005G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082F00_exact : edge (q11EdgeS005G010082X + frequencyEdge 0) q11EdgeS005G010082Y = q11EdgeS005G010082F00 := by
  rw [q11EdgeS005G010082F00U_exact]
  exact q11EdgeS005G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
