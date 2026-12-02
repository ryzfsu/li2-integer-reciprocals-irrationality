/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G000.Coordinates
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

def q11EdgeS005G000082P00U : Rat := ((615007863236613204711 : Rat) / 459594294761086445000)
def q11EdgeS005G000082P00LogArgument : Rat := ((619290044079306427524929343829609592593521 : Rat) / 211226915776940411304742236762738025000000)
def q11EdgeS005G000082P00AtanArgument : Rat := ((205002621078871068237 : Rat) / 163657967262500000000)
theorem q11EdgeS005G000082P00U_exact : q11EdgeS005G000082X - pinnedEdge 0 = q11EdgeS005G000082P00U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (8 : Int) * 459594294761086445000) * (459594294761086445000 : Int) = (615007863236613204711 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 0) = N3.frac (615007863236613204711) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P00U = N3.frac (615007863236613204711) (459594294761086445000) := by simp only [q11EdgeS005G000082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (615007863236613204711 : Int) * 459594294761086445000 = (615007863236613204711 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 0) = q11EdgeS005G000082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P00LogArgument_exact : q11EdgeS005G000082P00U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P00LogArgument := by
  have hBridge1 : q11EdgeS005G000082P00U = N3.frac (615007863236613204711) (459594294761086445000) := by simp only [q11EdgeS005G000082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (615007863236613204711 : Int) * (615007863236613204711 : Int) * (211226915776940411304742236762738025000000 : Int) = (378234671842864731829773093829609592593521 : Int) * 459594294761086445000 * 459594294761086445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00U * q11EdgeS005G000082P00U) = N3.frac (378234671842864731829773093829609592593521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00U ^ 2) = (q11EdgeS005G000082P00U * q11EdgeS005G000082P00U) := pow_two q11EdgeS005G000082P00U
  have hBridge8 : (q11EdgeS005G000082P00U ^ 2) = N3.frac (378234671842864731829773093829609592593521) (211226915776940411304742236762738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * (98194780357500000 : Int) * (8449076631077616452189689470509521 : Int) = (9642214889457667827806250000000000 : Int) * 91918858952217289 * 91918858952217289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G000082Y * q11EdgeS005G000082Y) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G000082Y ^ 2) = (q11EdgeS005G000082Y * q11EdgeS005G000082Y) := pow_two q11EdgeS005G000082Y
  have hBridge16 : (q11EdgeS005G000082Y ^ 2) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := hBridge15.trans hBridge14
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((378234671842864731829773093829609592593521 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 211226915776940411304742236762738025000000) * (211226915776940411304742236762738025000000 : Int) = (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P00U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P00LogArgument = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 = (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P00U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P00AtanArgument_exact : q11EdgeS005G000082P00U / q11EdgeS005G000082Y = q11EdgeS005G000082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P00U = N3.frac (615007863236613204711) (459594294761086445000) := by simp only [q11EdgeS005G000082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (615007863236613204711 : Int) * 91918858952217289 * (163657967262500000000 : Int) = (205002621078871068237 : Int) * 459594294761086445000 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00U / q11EdgeS005G000082Y) = N3.frac (205002621078871068237) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P00AtanArgument = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (205002621078871068237 : Int) * 163657967262500000000 = (205002621078871068237 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P00U / q11EdgeS005G000082Y) = q11EdgeS005G000082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P00LogK : Int := 2
def q11EdgeS005G000082P00LogDown : Rat := ((402953265879 : Rat) / 549755813888)
def q11EdgeS005G000082P00LogUp : Rat := ((805906531759 : Rat) / 1099511627776)
def q11EdgeS005G000082P00LogY : Rat := ((-146802548009 : Rat) / 952709079767)
theorem q11EdgeS005G000082P00LogK_exact : logRed q11EdgeS005G000082P00LogArgument = q11EdgeS005G000082P00LogK := by
  have hBridge1 : q11EdgeS005G000082P00LogArgument = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (211226915776940411304742236762738025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10366932519808831637828220510693395851119 : Int) * 619290044079306427524929343829609592593521 + (30394507601196965652024971214349509065776 : Int) * 211226915776940411304742236762738025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P00LogArgument.num = (619290044079306427524929343829609592593521 : Int) ∧ q11EdgeS005G000082P00LogArgument.den = (211226915776940411304742236762738025000000 : Nat) := N3.canonical hInt2 (-10366932519808831637828220510693395851119) (30394507601196965652024971214349509065776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 619290044079306427524929343829609592593521 := by decide +kernel
  have hInt6 : (619290044079306427524929343829609592593521 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 619290044079306427524929343829609592593521 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 211226915776940411304742236762738025000000 := by decide +kernel
  have hInt9 : (211226915776940411304742236762738025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 211226915776940411304742236762738025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (422453831553880822609484473525476050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (619290044079306427524929343829609592593521 : Int) * 1 * (422453831553880822609484473525476050000000 : Int) = (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P00LogArgument / pow2z (1 : Int)) = N3.frac (619290044079306427524929343829609592593521) (422453831553880822609484473525476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (422453831553880822609484473525476050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 422453831553880822609484473525476050000000 < (619290044079306427524929343829609592593521 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G000082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 619290044079306427524929343829609592593521 : Int) - (Nat.log2 211226915776940411304742236762738025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G000082P00LogArgument (1) he hBridge42
theorem q11EdgeS005G000082P00LogDown_exact : rdn (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK) = q11EdgeS005G000082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogArgument = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (844907663107761645218968947050952100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (619290044079306427524929343829609592593521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK) = N3.frac (619290044079306427524929343829609592593521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (844907663107761645218968947050952100000000 : Nat) := by decide +kernel
  have hInt17 : (805906531758 : Int) * 844907663107761645218968947050952100000000 ≤ (619290044079306427524929343829609592593521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (619290044079306427524929343829609592593521 : Int) * 1099511627776 < ((805906531758 : Int)+1) * 844907663107761645218968947050952100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK)) = N3.frac (805906531758) 1099511627776 := root129_rdn_cert (805906531758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P00LogDown = N3.frac (402953265879) (549755813888) := by simp only [q11EdgeS005G000082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (805906531758 : Int) * 549755813888 = (402953265879 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK)) = q11EdgeS005G000082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P00LogUp_exact : rup (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK) = q11EdgeS005G000082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogArgument = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211226915776940411304742236762738025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (844907663107761645218968947050952100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (619290044079306427524929343829609592593521 : Int) * 1 * (844907663107761645218968947050952100000000 : Int) = (619290044079306427524929343829609592593521 : Int) * 211226915776940411304742236762738025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK) = N3.frac (619290044079306427524929343829609592593521) (844907663107761645218968947050952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (844907663107761645218968947050952100000000 : Nat) := by decide +kernel
  have hInt17 : ((805906531759 : Int)-1) * 844907663107761645218968947050952100000000 < (619290044079306427524929343829609592593521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (619290044079306427524929343829609592593521 : Int) * 1099511627776 ≤ (805906531759 : Int) * 844907663107761645218968947050952100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK)) = N3.frac (805906531759) 1099511627776 := root129_rup_cert (805906531759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P00LogUp = N3.frac (805906531759) (1099511627776) := by simp only [q11EdgeS005G000082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (805906531759 : Int) * 1099511627776 = (805906531759 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P00LogArgument / pow2z q11EdgeS005G000082P00LogK)) = q11EdgeS005G000082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P00LogY_exact : logCoordinate q11EdgeS005G000082P00LogDown = q11EdgeS005G000082P00LogY := by
  have hBridge1 : q11EdgeS005G000082P00LogDown = N3.frac (402953265879) (549755813888) := by simp only [q11EdgeS005G000082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((402953265879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-146802548009 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P00LogDown - (1 : Rat)) = N3.frac (-146802548009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((402953265879 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (952709079767 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P00LogDown + (1 : Rat)) = N3.frac (952709079767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-146802548009 : Int) * 549755813888 * (952709079767 : Int) = (-146802548009 : Int) * 549755813888 * (952709079767 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P00LogDown - (1 : Rat)) / (q11EdgeS005G000082P00LogDown + (1 : Rat))) = N3.frac (-146802548009) (952709079767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P00LogDown = ((q11EdgeS005G000082P00LogDown - (1 : Rat)) / (q11EdgeS005G000082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P00LogDown = N3.frac (-146802548009) (952709079767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-146802548009 : Int) * 952709079767 = (-146802548009 : Int) * 952709079767 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P00LogDown = q11EdgeS005G000082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P00LogH0 : Rat := ((2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452 : Rat) / 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785)
def q11EdgeS005G000082P00LogH1 : Rat := ((795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107 : Rat) / 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065)
def q11EdgeS005G000082P00LogH2 : Rat := ((527151126380042940118989376812721984337572526280496609158077525028893399392 : Rat) / 2590985989331431869189891287298043551749879768562996253973811574666392006585)
def q11EdgeS005G000082P00LogH3 : Rat := ((83095294483993736068813769180887904176128719326415 : Rat) / 570918941183886236177785802985044830530340026676053)
def q11EdgeS005G000082P00LogH4 : Rat := ((10178159390292736405293908 : Rat) / 89857804476377912908654611)
def q11EdgeS005G000082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P00LogP1 : Rat := ((21550988101934749864081 : Rat) / 907654590670483968774289)
def q11EdgeS005G000082P00LogP2 : Rat := ((464445088169733152598315753908761447973974561 : Rat) / 823836855965203804008348922056341746797027455521)
def q11EdgeS005G000082P00LogP3 : Rat := ((10009250569147955023031266170577877487890392129756424134720101643441 : Rat) / 747759304280355517803720429234644603679618980826261545158387178835899569)
def q11EdgeS005G000082P00LogP4 : Rat := ((215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721 : Rat) / 678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441)
def q11EdgeS005G000082P00LogP5 : Rat := ((4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401 : Rat) / 616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449)
def q11EdgeS005G000082P00LogP6 : Rat := ((100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481 : Rat) / 559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761)
theorem q11EdgeS005G000082P00LogH6_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 6 0 = q11EdgeS005G000082P00LogH6 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P00LogH5_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 5 1 = q11EdgeS005G000082P00LogH5 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 907654590670483968774289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH6)) = q11EdgeS005G000082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 5 0 q11EdgeS005G000082P00LogH6 q11EdgeS005G000082P00LogH5 q11EdgeS005G000082P00LogH6_exact hBridge32
theorem q11EdgeS005G000082P00LogH4_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 4 2 = q11EdgeS005G000082P00LogH4 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH4 = N3.frac (10178159390292736405293908) (89857804476377912908654611) := by simp only [q11EdgeS005G000082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9984200497375323656517179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (1 : Int) * (9984200497375323656517179 : Int) = (21550988101934749864081 : Int) * 907654590670483968774289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH5) = N3.frac (21550988101934749864081) (9984200497375323656517179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9984200497375323656517179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89857804476377912908654611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9984200497375323656517179 + (21550988101934749864081 : Int) * 9) * (89857804476377912908654611 : Int) = (10178159390292736405293908 : Int) * 9 * 9984200497375323656517179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH5)) = N3.frac (10178159390292736405293908) (89857804476377912908654611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89857804476377912908654611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89857804476377912908654611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10178159390292736405293908 : Int) * 89857804476377912908654611 = (10178159390292736405293908 : Int) * 89857804476377912908654611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH5)) = q11EdgeS005G000082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 4 1 q11EdgeS005G000082P00LogH5 q11EdgeS005G000082P00LogH4 q11EdgeS005G000082P00LogH5_exact hBridge32
theorem q11EdgeS005G000082P00LogH3_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 3 3 = q11EdgeS005G000082P00LogH3 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH3 = N3.frac (83095294483993736068813769180887904176128719326415) (570918941183886236177785802985044830530340026676053) := by simp only [q11EdgeS005G000082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH4 = N3.frac (10178159390292736405293908) (89857804476377912908654611) := by simp only [q11EdgeS005G000082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89857804476377912908654611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (81559848740555176596826543283577832932905718096579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (10178159390292736405293908 : Int) * (81559848740555176596826543283577832932905718096579 : Int) = (219349391919794210283889413901438749031857318548 : Int) * 907654590670483968774289 * 89857804476377912908654611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH4) = N3.frac (219349391919794210283889413901438749031857318548) (81559848740555176596826543283577832932905718096579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81559848740555176596826543283577832932905718096579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (570918941183886236177785802985044830530340026676053 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 81559848740555176596826543283577832932905718096579 + (219349391919794210283889413901438749031857318548 : Int) * 7) * (570918941183886236177785802985044830530340026676053 : Int) = (83095294483993736068813769180887904176128719326415 : Int) * 7 * 81559848740555176596826543283577832932905718096579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH4)) = N3.frac (83095294483993736068813769180887904176128719326415) (570918941183886236177785802985044830530340026676053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570918941183886236177785802985044830530340026676053 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (570918941183886236177785802985044830530340026676053 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83095294483993736068813769180887904176128719326415 : Int) * 570918941183886236177785802985044830530340026676053 = (83095294483993736068813769180887904176128719326415 : Int) * 570918941183886236177785802985044830530340026676053 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH4)) = q11EdgeS005G000082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 3 2 q11EdgeS005G000082P00LogH4 q11EdgeS005G000082P00LogH3 q11EdgeS005G000082P00LogH4_exact hBridge32
theorem q11EdgeS005G000082P00LogH2_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 2 4 = q11EdgeS005G000082P00LogH2 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH2 = N3.frac (527151126380042940118989376812721984337572526280496609158077525028893399392) (2590985989331431869189891287298043551749879768562996253973811574666392006585) := by simp only [q11EdgeS005G000082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH3 = N3.frac (83095294483993736068813769180887904176128719326415) (570918941183886236177785802985044830530340026676053) := by simp only [q11EdgeS005G000082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (570918941183886236177785802985044830530340026676053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (518197197866286373837978257459608710349975953712599250794762314933278401317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (83095294483993736068813769180887904176128719326415 : Int) * (518197197866286373837978257459608710349975953712599250794762314933278401317 : Int) = (1790785702751313256202223870622654797519314513579471672663042019122999615 : Int) * 907654590670483968774289 * 570918941183886236177785802985044830530340026676053 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH3) = N3.frac (1790785702751313256202223870622654797519314513579471672663042019122999615) (518197197866286373837978257459608710349975953712599250794762314933278401317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (518197197866286373837978257459608710349975953712599250794762314933278401317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2590985989331431869189891287298043551749879768562996253973811574666392006585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 518197197866286373837978257459608710349975953712599250794762314933278401317 + (1790785702751313256202223870622654797519314513579471672663042019122999615 : Int) * 5) * (2590985989331431869189891287298043551749879768562996253973811574666392006585 : Int) = (527151126380042940118989376812721984337572526280496609158077525028893399392 : Int) * 5 * 518197197866286373837978257459608710349975953712599250794762314933278401317 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH3)) = N3.frac (527151126380042940118989376812721984337572526280496609158077525028893399392) (2590985989331431869189891287298043551749879768562996253973811574666392006585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2590985989331431869189891287298043551749879768562996253973811574666392006585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2590985989331431869189891287298043551749879768562996253973811574666392006585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (527151126380042940118989376812721984337572526280496609158077525028893399392 : Int) * 2590985989331431869189891287298043551749879768562996253973811574666392006585 = (527151126380042940118989376812721984337572526280496609158077525028893399392 : Int) * 2590985989331431869189891287298043551749879768562996253973811574666392006585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH3)) = q11EdgeS005G000082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 2 3 q11EdgeS005G000082P00LogH3 q11EdgeS005G000082P00LogH2 q11EdgeS005G000082P00LogH3_exact hBridge32
theorem q11EdgeS005G000082P00LogH1_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 1 5 = q11EdgeS005G000082P00LogH1 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH1 = N3.frac (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107) (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065) := by simp only [q11EdgeS005G000082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH2 = N3.frac (527151126380042940118989376812721984337572526280496609158077525028893399392) (2590985989331431869189891287298043551749879768562996253973811574666392006585) := by simp only [q11EdgeS005G000082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2590985989331431869189891287298043551749879768562996253973811574666392006585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (527151126380042940118989376812721984337572526280496609158077525028893399392 : Int) * (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) = (11360627652537807050107286775663545731822908648946678742098750375824905677858451615271510048038752 : Int) * 907654590670483968774289 * 2590985989331431869189891287298043551749879768562996253973811574666392006585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH2) = N3.frac (11360627652537807050107286775663545731822908648946678742098750375824905677858451615271510048038752) (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 + (11360627652537807050107286775663545731822908648946678742098750375824905677858451615271510048038752 : Int) * 3) * (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) = (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107 : Int) * 3 * 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH2)) = N3.frac (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107) (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107 : Int) * 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 = (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107 : Int) * 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH2)) = q11EdgeS005G000082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 1 4 q11EdgeS005G000082P00LogH2 q11EdgeS005G000082P00LogH1 q11EdgeS005G000082P00LogH2_exact hBridge32
theorem q11EdgeS005G000082P00LogH0_exact : hsum (q11EdgeS005G000082P00LogY ^ 2) 0 6 = q11EdgeS005G000082P00LogH0 := by
  have hBridge1 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge8 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P00LogH0 = N3.frac (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452) (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785) := by simp only [q11EdgeS005G000082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P00LogH1 = N3.frac (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107) (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065) := by simp only [q11EdgeS005G000082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21550988101934749864081 : Int) * (795267403512397719219440775437869623773513867998656288229444703040974633236513403050424486603603107 : Int) * (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) = (17138798350952224950218970709374527992985721962280017046061101693986632232632595913658314942421003522325702016593119299667 : Int) * 907654590670483968774289 * 2351720327579579736508000465986618234125072878049128828462037857995449182675964854305458929666693065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH1) = N3.frac (17138798350952224950218970709374527992985721962280017046061101693986632232632595913658314942421003522325702016593119299667) (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 + (17138798350952224950218970709374527992985721962280017046061101693986632232632595913658314942421003522325702016593119299667 : Int) * 1) * (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) = (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452 : Int) * 1 * 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH1)) = N3.frac (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452) (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452 : Int) * 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 = (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452 : Int) * 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P00LogY ^ 2) * q11EdgeS005G000082P00LogH1)) = q11EdgeS005G000082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 0 5 q11EdgeS005G000082P00LogH1 q11EdgeS005G000082P00LogH0 q11EdgeS005G000082P00LogH1_exact hBridge32
theorem q11EdgeS005G000082P00LogP0_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P00LogP0 := by
  have hBridge1 : q11EdgeS005G000082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P00LogP1_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P00LogP1 := by
  have hBridge1 : q11EdgeS005G000082P00LogP1 = N3.frac (21550988101934749864081) (907654590670483968774289) := by simp only [q11EdgeS005G000082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21550988101934749864081 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 1 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP0 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21550988101934749864081 : Int) * 907654590670483968774289 = (21550988101934749864081 : Int) * 907654590670483968774289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP0 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 0 q11EdgeS005G000082P00LogP0 q11EdgeS005G000082P00LogP1 q11EdgeS005G000082P00LogP0_exact hBridge19
theorem q11EdgeS005G000082P00LogP2_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P00LogP2 := by
  have hBridge1 : q11EdgeS005G000082P00LogP2 = N3.frac (464445088169733152598315753908761447973974561) (823836855965203804008348922056341746797027455521) := by simp only [q11EdgeS005G000082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP1 = N3.frac (21550988101934749864081) (907654590670483968774289) := by simp only [q11EdgeS005G000082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (823836855965203804008348922056341746797027455521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21550988101934749864081 : Int) * (21550988101934749864081 : Int) * (823836855965203804008348922056341746797027455521 : Int) = (464445088169733152598315753908761447973974561 : Int) * 907654590670483968774289 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP1 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (464445088169733152598315753908761447973974561) (823836855965203804008348922056341746797027455521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (823836855965203804008348922056341746797027455521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (823836855965203804008348922056341746797027455521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464445088169733152598315753908761447973974561 : Int) * 823836855965203804008348922056341746797027455521 = (464445088169733152598315753908761447973974561 : Int) * 823836855965203804008348922056341746797027455521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP1 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 1 q11EdgeS005G000082P00LogP1 q11EdgeS005G000082P00LogP2 q11EdgeS005G000082P00LogP1_exact hBridge19
theorem q11EdgeS005G000082P00LogP3_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P00LogP3 := by
  have hBridge1 : q11EdgeS005G000082P00LogP3 = N3.frac (10009250569147955023031266170577877487890392129756424134720101643441) (747759304280355517803720429234644603679618980826261545158387178835899569) := by simp only [q11EdgeS005G000082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP2 = N3.frac (464445088169733152598315753908761447973974561) (823836855965203804008348922056341746797027455521) := by simp only [q11EdgeS005G000082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (823836855965203804008348922056341746797027455521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (747759304280355517803720429234644603679618980826261545158387178835899569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (464445088169733152598315753908761447973974561 : Int) * (21550988101934749864081 : Int) * (747759304280355517803720429234644603679618980826261545158387178835899569 : Int) = (10009250569147955023031266170577877487890392129756424134720101643441 : Int) * 823836855965203804008348922056341746797027455521 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP2 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (10009250569147955023031266170577877487890392129756424134720101643441) (747759304280355517803720429234644603679618980826261545158387178835899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747759304280355517803720429234644603679618980826261545158387178835899569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (747759304280355517803720429234644603679618980826261545158387178835899569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10009250569147955023031266170577877487890392129756424134720101643441 : Int) * 747759304280355517803720429234644603679618980826261545158387178835899569 = (10009250569147955023031266170577877487890392129756424134720101643441 : Int) * 747759304280355517803720429234644603679618980826261545158387178835899569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP2 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 2 q11EdgeS005G000082P00LogP2 q11EdgeS005G000082P00LogP3 q11EdgeS005G000082P00LogP2_exact hBridge19
theorem q11EdgeS005G000082P00LogP4_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P00LogP4 := by
  have hBridge1 : q11EdgeS005G000082P00LogP4 = N3.frac (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721) (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441) := by simp only [q11EdgeS005G000082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP3 = N3.frac (10009250569147955023031266170577877487890392129756424134720101643441) (747759304280355517803720429234644603679618980826261545158387178835899569) := by simp only [q11EdgeS005G000082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (747759304280355517803720429234644603679618980826261545158387178835899569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10009250569147955023031266170577877487890392129756424134720101643441 : Int) * (21550988101934749864081 : Int) * (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 : Int) = (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721 : Int) * 747759304280355517803720429234644603679618980826261545158387178835899569 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP3 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721) (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721 : Int) * 678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 = (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721 : Int) * 678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP3 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 3 q11EdgeS005G000082P00LogP3 q11EdgeS005G000082P00LogP4 q11EdgeS005G000082P00LogP3_exact hBridge19
theorem q11EdgeS005G000082P00LogP5_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P00LogP5 := by
  have hBridge1 : q11EdgeS005G000082P00LogP5 = N3.frac (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401) (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449) := by simp only [q11EdgeS005G000082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP4 = N3.frac (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721) (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441) := by simp only [q11EdgeS005G000082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (215709239924991202018893721042845251312922616723635758322377741058873738739725979475142721 : Int) * (21550988101934749864081 : Int) * (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 : Int) = (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401 : Int) * 678707165246631958588167522651260673629169661774640354534498660316146950267233724186279633381441 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP4 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401) (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401 : Int) * 616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 = (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401 : Int) * 616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP4 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 4 q11EdgeS005G000082P00LogP4 q11EdgeS005G000082P00LogP5 q11EdgeS005G000082P00LogP4_exact hBridge19
theorem q11EdgeS005G000082P00LogP6_exact : (q11EdgeS005G000082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P00LogP6 := by
  have hBridge1 : q11EdgeS005G000082P00LogP6 = N3.frac (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481) (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761) := by simp only [q11EdgeS005G000082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P00LogP5 = N3.frac (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401) (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449) := by simp only [q11EdgeS005G000082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge10 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge9.trans hBridge8
  have hInt11 : (616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4648747263100873709939767104100253040767933868787128535844963802219041042076739359975270169097337075172826504401 : Int) * (21550988101934749864081 : Int) * (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 : Int) = (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481 : Int) * 616031674257056253043349158124801370725228581001860474487999957311843590656173191244273358013482617277834090289170570449 * 907654590670483968774289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P00LogP5 * (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481) (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481 : Int) * 559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 = (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481 : Int) * 559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P00LogP5 * (q11EdgeS005G000082P00LogY ^ 2)) = q11EdgeS005G000082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00LogY ^ 2) 5 q11EdgeS005G000082P00LogP5 q11EdgeS005G000082P00LogP6 q11EdgeS005G000082P00LogP5_exact hBridge19
def q11EdgeS005G000082P00LogPositive : QI := ⟨((591339753679 : Rat) / 549755813888), ((295669876871 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P00LogPositive_exact : logPos q11EdgeS005G000082P00LogArgument q11EdgeS005G000082P00LogK = q11EdgeS005G000082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P00LogArgument q11EdgeS005G000082P00LogK q11EdgeS005G000082P00LogDown q11EdgeS005G000082P00LogUp q11EdgeS005G000082P00LogY q11EdgeS005G000082P00LogH0 q11EdgeS005G000082P00LogP6 q11EdgeS005G000082P00LogPositive
    q11EdgeS005G000082P00LogDown_exact q11EdgeS005G000082P00LogUp_exact q11EdgeS005G000082P00LogY_exact q11EdgeS005G000082P00LogH0_exact q11EdgeS005G000082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00LogDown = N3.frac (402953265879) (549755813888) := by simp only [q11EdgeS005G000082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P00LogUp = N3.frac (805906531759) (1099511627776) := by simp only [q11EdgeS005G000082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P00LogY = N3.frac (-146802548009) (952709079767) := by simp only [q11EdgeS005G000082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P00LogH0 = N3.frac (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452) (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785) := by simp only [q11EdgeS005G000082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P00LogP6 = N3.frac (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481) (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761) := by simp only [q11EdgeS005G000082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (402953265879 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (952709079767 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-146802548009 : Int) * 1 < (0 : Int) * 952709079767 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082P00LogY) = N3.frac (146802548009) (952709079767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-146802548009) (952709079767))
  have hInt18 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-146802548009 : Int) * (2151688549651652141745423803611811277555902755133726561146980953779524673856272703575065500459138272390020824868569145905452 : Int) * (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) = (-315873361610652243764750250985774312672848038391854264707858145572627280934985540732374779066472257775305351315277903156921243004845068 : Int) * 952709079767 * 2134549751300699916795204832902436749562917033171446544100919852085538041623640107661407185516717268867695122851976026605785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0) = N3.frac (-315873361610652243764750250985774312672848038391854264707858145572627280934985540732374779066472257775305351315277903156921243004845068) (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-315873361610652243764750250985774312672848038391854264707858145572627280934985540732374779066472257775305351315277903156921243004845068 : Int) * (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) = (-631746723221304487529500501971548625345696076783708529415716291145254561869971081464749558132944515550610702630555806313842486009690136 : Int) * 1 * 2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) = N3.frac (-631746723221304487529500501971548625345696076783708529415716291145254561869971081464749558132944515550610702630555806313842486009690136) (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (532701543916253280781523288547397953347911873514658447195021174059159510072996078014729939260194912414097217270765896310786025241349058854920988072537997687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (146802548009 : Int) * (100185096955988661557946108734134325111933317216241835513664331769601627344039063855976795787185515939920716232360216787074429098320481 : Int) * (532701543916253280781523288547397953347911873514658447195021174059159510072996078014729939260194912414097217270765896310786025241349058854920988072537997687 : Int) = (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 952709079767 * 559143977137841309809538409913150405638703388896510083443214400246325421114271211873361311541911721890341014143809097113143442349380653454385761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) = N3.frac (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329) (532701543916253280781523288547397953347911873514658447195021174059159510072996078014729939260194912414097217270765896310786025241349058854920988072537997687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (952709079767 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-146802548009 : Int) * (-146802548009 : Int) * (907654590670483968774289 : Int) = (21550988101934749864081 : Int) * 952709079767 * 952709079767 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) = N3.frac (21550988101934749864081) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082P00LogY ^ 2) = (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogY) := pow_two q11EdgeS005G000082P00LogY
  have hBridge39 : (q11EdgeS005G000082P00LogY ^ 2) = N3.frac (21550988101934749864081) (907654590670483968774289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 907654590670483968774289 - (21550988101934749864081 : Int) * 1) * (907654590670483968774289 : Int) = (886103602568549218910208 : Int) * 1 * 907654590670483968774289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2)) = N3.frac (886103602568549218910208) (907654590670483968774289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (532701543916253280781523288547397953347911873514658447195021174059159510072996078014729939260194912414097217270765896310786025241349058854920988072537997687 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (907654590670483968774289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (520053291207763154139462604826731496402920889790597318749408416320142292139363620720198557029212815360484172127216682936535892404269259992744293754065649664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (886103602568549218910208 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 907654590670483968774289 * (520053291207763154139462604826731496402920889790597318749408416320142292139363620720198557029212815360484172127216682936535892404269259992744293754065649664 : Int) = (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 532701543916253280781523288547397953347911873514658447195021174059159510072996078014729939260194912414097217270765896310786025241349058854920988072537997687 * (886103602568549218910208 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))) = N3.frac (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329) (520053291207763154139462604826731496402920889790597318749408416320142292139363620720198557029212815360484172127216682936535892404269259992744293754065649664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (520053291207763154139462604826731496402920889790597318749408416320142292139363620720198557029212815360484172127216682936535892404269259992744293754065649664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * (260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 : Int) = (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 1 * 520053291207763154139462604826731496402920889790597318749408416320142292139363620720198557029212815360484172127216682936535892404269259992744293754065649664 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2)))) = N3.frac (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329) (260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G000082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G000082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((805906531759 : Int) * 549755813888 - (402953265879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (805906531758 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (402953265879 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (805906531758 : Int) = (1 : Int) * 1099511627776 * (402953265879 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) / q11EdgeS005G000082P00LogDown) = N3.frac (1) (805906531758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-631746723221304487529500501971548625345696076783708529415716291145254561869971081464749558132944515550610702630555806313842486009690136 : Int) * 260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 - (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095) * (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) = (-93298841243199421364914778733992261290582301014107899245372772576272755882807501485281810847175297352657903545535072663535289291005490851452820262397676758043 : Int) * 2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 * 260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) = N3.frac (-93298841243199421364914778733992261290582301014107899245372772576272755882807501485281810847175297352657903545535072663535289291005490851452820262397676758043) (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-93298841243199421364914778733992261290582301014107899245372772576272755882807501485281810847175297352657903545535072663535289291005490851452820262397676758043 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) * (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Int) = (30808259920342149166055771237330597522237895025760613120068317787604983080747986918228527696531990051202844574378310539528620142852736861720922901400587653188074097383474389 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogK : Rat) * L2.lo)) = N3.frac (30808259920342149166055771237330597522237895025760613120068317787604983080747986918228527696531990051202844574378310539528620142852736861720922901400587653188074097383474389) (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-631746723221304487529500501971548625345696076783708529415716291145254561869971081464749558132944515550610702630555806313842486009690136 : Int) * 260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 + (14707427505667845248420036362877488479299405099443968292548989240117846824977821831688450225138290650759645704354726324266141608362458993270472329 : Int) * 2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095) * (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) = (-93298841209225263826822056210141977292335302626926273465657205820484590738135275319583042415974977332588452142280291086475871481950703736135539987942885678053 : Int) * 2033604929278568529032973064152751519368009326140938650570619734658634703404329509522892046133913159617659338566620092865142535828652095 * 260026645603881577069731302413365748201460444895298659374704208160071146069681810360099278514606407680242086063608341468267946202134629996372146877032824832 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) = N3.frac (-93298841209225263826822056210141977292335302626926273465657205820484590738135275319583042415974977332588452142280291086475871481950703736135539987942885678053) (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (805906531758 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-93298841209225263826822056210141977292335302626926273465657205820484590738135275319583042415974977332588452142280291086475871481950703736135539987942885678053 : Int) * 805906531758 + (1 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) * (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) = (-93298841208852601782481326836023942270844743577364677278162877099804348242186004545177399531358079544791815117978984431618799489796580210599003710277311912933 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 * 805906531758 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) / q11EdgeS005G000082P00LogDown)) = N3.frac (-93298841208852601782481326836023942270844743577364677278162877099804348242186004545177399531358079544791815117978984431618799489796580210599003710277311912933) (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-93298841208852601782481326836023942270844743577364677278162877099804348242186004545177399531358079544791815117978984431618799489796580210599003710277311912933 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960) * (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Int) = (30808259923617717134713657117735383199458109559119959209007533362267816060310466286529363846056505469236245850101274734175250336564575193863325121921302969998836470285957931 : Int) * 300330775672483221515539654287437439172686813854069951577783360424882173710482490965914666684370400870679609403467634395849477863465497645809829642972912680960 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) / q11EdgeS005G000082P00LogDown)) + ((q11EdgeS005G000082P00LogK : Rat) * L2.hi)) = N3.frac (30808259923617717134713657117735383199458109559119959209007533362267816060310466286529363846056505469236245850101274734175250336564575193863325121921302969998836470285957931) (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1182679507358 : Int) * 28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 ≤ (30808259920342149166055771237330597522237895025760613120068317787604983080747986918228527696531990051202844574378310539528620142852736861720922901400587653188074097383474389 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (30808259920342149166055771237330597522237895025760613120068317787604983080747986918228527696531990051202844574378310539528620142852736861720922901400587653188074097383474389 : Int) * 1099511627776 < ((1182679507358 : Int)+1) * 28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogK : Rat) * L2.lo))) = N3.frac (1182679507358) 1099511627776 := root129_rdn_cert (1182679507358 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1182679507484 : Int)-1) * 28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 < (30808259923617717134713657117735383199458109559119959209007533362267816060310466286529363846056505469236245850101274734175250336564575193863325121921302969998836470285957931 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (30808259923617717134713657117735383199458109559119959209007533362267816060310466286529363846056505469236245850101274734175250336564575193863325121921302969998836470285957931 : Int) * 1099511627776 ≤ (1182679507484 : Int) * 28641774718521425391725507191413635175007516274840350301531158487785546656654595467177836101948776328151665630671275558075855051371145023900015796944896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) / q11EdgeS005G000082P00LogDown)) + ((q11EdgeS005G000082P00LogK : Rat) * L2.hi))) = N3.frac (1182679507484) 1099511627776 := root129_rup_cert (1182679507484 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082P00LogPositive.lo = N3.frac (591339753679) (549755813888) := by simp only [q11EdgeS005G000082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082P00LogPositive.hi = N3.frac (295669876871) (274877906944) := by simp only [q11EdgeS005G000082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1182679507358 : Int) * 549755813888 = (591339753679 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogK : Rat) * L2.lo))) = q11EdgeS005G000082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1182679507484 : Int) * 274877906944 = (295669876871 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082P00LogY * q11EdgeS005G000082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P00LogY) * q11EdgeS005G000082P00LogP6) / ((1 : Rat) - (q11EdgeS005G000082P00LogY ^ 2))))) + ((q11EdgeS005G000082P00LogUp - q11EdgeS005G000082P00LogDown) / q11EdgeS005G000082P00LogDown)) + ((q11EdgeS005G000082P00LogK : Rat) * L2.hi))) = q11EdgeS005G000082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082P00LogValue : QI := ⟨((591339753679 : Rat) / 549755813888), ((295669876871 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P00LogValue_exact : logI q11EdgeS005G000082P00LogArgument = q11EdgeS005G000082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P00LogArgument q11EdgeS005G000082P00LogK q11EdgeS005G000082P00LogPositive q11EdgeS005G000082P00LogValue q11EdgeS005G000082P00LogK_exact q11EdgeS005G000082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00LogArgument = N3.frac (619290044079306427524929343829609592593521) (211226915776940411304742236762738025000000) := by simp only [q11EdgeS005G000082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211226915776940411304742236762738025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211226915776940411304742236762738025000000 < (619290044079306427524929343829609592593521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P00LogPositive.lo = N3.frac (591339753679) (549755813888) := by simp only [q11EdgeS005G000082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P00LogPositive.hi = N3.frac (295669876871) (274877906944) := by simp only [q11EdgeS005G000082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P00LogValue.lo = N3.frac (591339753679) (549755813888) := by simp only [q11EdgeS005G000082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P00LogValue.hi = N3.frac (295669876871) (274877906944) := by simp only [q11EdgeS005G000082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (591339753679 : Int) * 549755813888 = (591339753679 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P00LogPositive.lo = q11EdgeS005G000082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (295669876871 : Int) * 274877906944 = (295669876871 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P00LogPositive.hi = q11EdgeS005G000082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P00AtanMagnitude : Rat := ((205002621078871068237 : Rat) / 163657967262500000000)
def q11EdgeS005G000082P00AtanReduced : Rat := ((163657967262500000000 : Rat) / 205002621078871068237)
def q11EdgeS005G000082P00AtanRatio : Rat := ((39624005813386795289 : Rat) / 1310984386102984272948)
def q11EdgeS005G000082P00AtanDown : Rat := ((2077020119 : Rat) / 68719476736)
def q11EdgeS005G000082P00AtanUp : Rat := ((33232321905 : Rat) / 1099511627776)
def q11EdgeS005G000082P00AtanIndex : Nat := 3
theorem q11EdgeS005G000082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P00AtanArgument = q11EdgeS005G000082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P00AtanArgument = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 163657967262500000000 ≤ (205002621078871068237 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P00AtanMagnitude = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (205002621078871068237 : Int) * 163657967262500000000 = (205002621078871068237 : Int) * 163657967262500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P00AtanArgument = q11EdgeS005G000082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P00AtanMagnitude = q11EdgeS005G000082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P00AtanMagnitude = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 163657967262500000000 < (205002621078871068237 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 163657967262500000000 * (205002621078871068237 : Int) = (163657967262500000000 : Int) * 1 * (205002621078871068237 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082P00AtanMagnitude) = N3.frac (163657967262500000000) (205002621078871068237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082P00AtanReduced = N3.frac (163657967262500000000) (205002621078871068237) := by simp only [q11EdgeS005G000082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (163657967262500000000 : Int) * 205002621078871068237 = (163657967262500000000 : Int) * 205002621078871068237 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082P00AtanMagnitude) = q11EdgeS005G000082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082P00AtanIndex_exact : atIdx q11EdgeS005G000082P00AtanReduced = q11EdgeS005G000082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P00AtanReduced = N3.frac (163657967262500000000) (205002621078871068237) := by simp only [q11EdgeS005G000082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (205002621078871068237 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 205002621078871068237 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (205002621078871068237 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 205002621078871068237 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (205002621078871068237 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 205002621078871068237 ≤ (163657967262500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P00AtanIndex]
theorem q11EdgeS005G000082P00AtanRatio_exact : (q11EdgeS005G000082P00AtanReduced - (q11EdgeS005G000082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P00AtanReduced * ((q11EdgeS005G000082P00AtanIndex : Rat) / 4)) = q11EdgeS005G000082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P00AtanReduced = N3.frac (163657967262500000000) (205002621078871068237) := by simp only [q11EdgeS005G000082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (820010484315484272948 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((163657967262500000000 : Int) * 4 - (3 : Int) * 205002621078871068237) * (820010484315484272948 : Int) = (39624005813386795289 : Int) * 205002621078871068237 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P00AtanReduced - ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (39624005813386795289) (820010484315484272948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (205002621078871068237 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68334207026290356079 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163657967262500000000 : Int) * (3 : Int) * (68334207026290356079 : Int) = (40914491815625000000 : Int) * 205002621078871068237 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P00AtanReduced * ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (40914491815625000000) (68334207026290356079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68334207026290356079 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68334207026290356079 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 68334207026290356079 + (40914491815625000000 : Int) * 1) * (68334207026290356079 : Int) = (109248698841915356079 : Int) * 1 * 68334207026290356079 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P00AtanReduced * ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (109248698841915356079) (68334207026290356079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (820010484315484272948 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (68334207026290356079 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1310984386102984272948 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (109248698841915356079 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (39624005813386795289 : Int) * 68334207026290356079 * (1310984386102984272948 : Int) = (39624005813386795289 : Int) * 820010484315484272948 * (109248698841915356079 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P00AtanReduced - ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P00AtanReduced * ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39624005813386795289) (1310984386102984272948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P00AtanRatio = N3.frac (39624005813386795289) (1310984386102984272948) := by simp only [q11EdgeS005G000082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1310984386102984272948 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1310984386102984272948 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (39624005813386795289 : Int) * 1310984386102984272948 = (39624005813386795289 : Int) * 1310984386102984272948 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P00AtanReduced - ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P00AtanReduced * ((q11EdgeS005G000082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P00AtanDown_exact : rdn q11EdgeS005G000082P00AtanRatio = q11EdgeS005G000082P00AtanDown := by
  have hBridge1 : q11EdgeS005G000082P00AtanRatio = N3.frac (39624005813386795289) (1310984386102984272948) := by simp only [q11EdgeS005G000082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1310984386102984272948 : Nat) := by decide +kernel
  have hInt3 : (33232321904 : Int) * 1310984386102984272948 ≤ (39624005813386795289 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39624005813386795289 : Int) * 1099511627776 < ((33232321904 : Int)+1) * 1310984386102984272948 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P00AtanRatio) = N3.frac (33232321904) 1099511627776 := root129_rdn_cert (33232321904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33232321904 : Int) * 68719476736 = (2077020119 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P00AtanRatio) = q11EdgeS005G000082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P00AtanUp_exact : rup q11EdgeS005G000082P00AtanRatio = q11EdgeS005G000082P00AtanUp := by
  have hBridge1 : q11EdgeS005G000082P00AtanRatio = N3.frac (39624005813386795289) (1310984386102984272948) := by simp only [q11EdgeS005G000082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1310984386102984272948 : Nat) := by decide +kernel
  have hInt3 : ((33232321905 : Int)-1) * 1310984386102984272948 < (39624005813386795289 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39624005813386795289 : Int) * 1099511627776 ≤ (33232321905 : Int) * 1310984386102984272948 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P00AtanRatio) = N3.frac (33232321905) 1099511627776 := root129_rup_cert (33232321905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P00AtanUp = N3.frac (33232321905) (1099511627776) := by simp only [q11EdgeS005G000082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33232321905 : Int) * 1099511627776 = (33232321905 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P00AtanRatio) = q11EdgeS005G000082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P00AtanH0 : Rat := ((8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G000082P00AtanH1 : Rat := ((574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G000082P00AtanH2 : Rat := ((72933830118218026684803532926006375601618091109302850474167191761973 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G000082P00AtanH3 : Rat := ((2206206276302916689221002170873232941634660895 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G000082P00AtanH4 : Rat := ((51907205198393520383207 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G000082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P00AtanP1 : Rat := ((4314012574730774161 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G000082P00AtanP2 : Rat := ((18610704494935243315150631702385253921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G000082P00AtanP3 : Rat := ((80286813215749180940214501051093072678307388286890735281 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G000082P00AtanP4 : Rat := ((346358321797802869973389319479574175144160088426149055941793227667645874241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G000082P00AtanP5 : Rat := ((1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G000082P00AtanP6 : Rat := ((6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G000082P00AtanH6_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 6 0 = q11EdgeS005G000082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P00AtanH5_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 5 1 = q11EdgeS005G000082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4314012574730774161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH6)) = q11EdgeS005G000082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 5 0 q11EdgeS005G000082P00AtanH6 q11EdgeS005G000082P00AtanH5 q11EdgeS005G000082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee0021a67eadf4b2 : q11EdgeS005G000082P00AtanH4 = N3.frac (51907205198393520383207) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanH4_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 4 2 = q11EdgeS005G000082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH4 = N3.frac (51907205198393520383207) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ee0021a67eadf4b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4314012574730774161 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-4314012574730774161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH5) = N3.frac (-4314012574730774161) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-4314012574730774161 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51907205198393520383207 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH5)) = N3.frac (51907205198393520383207) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51907205198393520383207 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51907205198393520383207 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH5)) = q11EdgeS005G000082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 4 1 q11EdgeS005G000082P00AtanH5 q11EdgeS005G000082P00AtanH4 q11EdgeS005G000082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ddd67eb1989b82c : q11EdgeS005G000082P00AtanH3 = N3.frac (2206206276302916689221002170873232941634660895) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanH3_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 3 3 = q11EdgeS005G000082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH3 = N3.frac (2206206276302916689221002170873232941634660895) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0ddd67eb1989b82c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH4 = N3.frac (51907205198393520383207) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ee0021a67eadf4b2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4314012574730774161 : Int) * (51907205198393520383207 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-223928335945000255861991159850692493914327 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH4) = N3.frac (-223928335945000255861991159850692493914327) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-223928335945000255861991159850692493914327 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206206276302916689221002170873232941634660895 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH4)) = N3.frac (2206206276302916689221002170873232941634660895) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206206276302916689221002170873232941634660895 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206206276302916689221002170873232941634660895 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH4)) = q11EdgeS005G000082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 3 2 q11EdgeS005G000082P00AtanH4 q11EdgeS005G000082P00AtanH3 q11EdgeS005G000082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3923fd180e66cf78 : q11EdgeS005G000082P00AtanH2 = N3.frac (72933830118218026684803532926006375601618091109302850474167191761973) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanH2_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 2 4 = q11EdgeS005G000082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH2 = N3.frac (72933830118218026684803532926006375601618091109302850474167191761973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3923fd180e66cf78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH3 = N3.frac (2206206276302916689221002170873232941634660895) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0ddd67eb1989b82c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4314012574730774161 : Int) * (2206206276302916689221002170873232941634660895 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-9517601618420739370732051755446799075242000655536725014063134095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH3) = N3.frac (-9517601618420739370732051755446799075242000655536725014063134095) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-9517601618420739370732051755446799075242000655536725014063134095 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72933830118218026684803532926006375601618091109302850474167191761973 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH3)) = N3.frac (72933830118218026684803532926006375601618091109302850474167191761973) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72933830118218026684803532926006375601618091109302850474167191761973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72933830118218026684803532926006375601618091109302850474167191761973 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH3)) = q11EdgeS005G000082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 2 3 q11EdgeS005G000082P00AtanH3 q11EdgeS005G000082P00AtanH2 q11EdgeS005G000082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9baa1696674f03d6 : q11EdgeS005G000082P00AtanH1 = N3.frac (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanH1_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 1 5 = q11EdgeS005G000082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH1 = N3.frac (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9baa1696674f03d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH2 = N3.frac (72933830118218026684803532926006375601618091109302850474167191761973) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3923fd180e66cf78
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4314012574730774161 : Int) * (72933830118218026684803532926006375601618091109302850474167191761973 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-314637460253270632104867285028077429173385444002333436092421477289588718782083930779653 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH2) = N3.frac (-314637460253270632104867285028077429173385444002333436092421477289588718782083930779653) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-314637460253270632104867285028077429173385444002333436092421477289588718782083930779653 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH2)) = N3.frac (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH2)) = q11EdgeS005G000082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 1 4 q11EdgeS005G000082P00AtanH2 q11EdgeS005G000082P00AtanH1 q11EdgeS005G000082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb9d08529aecc49c : q11EdgeS005G000082P00AtanH0 = N3.frac (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanH0_exact : hsum (-q11EdgeS005G000082P00AtanDown ^ 2) 0 6 = q11EdgeS005G000082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge8 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (-4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P00AtanH0 = N3.frac (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_eb9d08529aecc49c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P00AtanH1 = N3.frac (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9baa1696674f03d6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4314012574730774161 : Int) * (574093700593050301057361629324549992886853468726934280207643471834309630330693964809900027 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-2476647443432143098162215100357226653748737441137956568826278405123106153772750293454955270842657714724802347 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH1) = N3.frac (-2476647443432143098162215100357226653748737441137956568826278405123106153772750293454955270842657714724802347) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-2476647443432143098162215100357226653748737441137956568826278405123106153772750293454955270842657714724802347 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH1)) = N3.frac (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P00AtanDown ^ 2)) * q11EdgeS005G000082P00AtanH1)) = q11EdgeS005G000082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P00AtanDown ^ 2) 0 5 q11EdgeS005G000082P00AtanH1 q11EdgeS005G000082P00AtanH0 q11EdgeS005G000082P00AtanH1_exact hBridge33
theorem q11EdgeS005G000082P00AtanP0_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7337f6a3249c7df : q11EdgeS005G000082P00AtanP1 = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP1_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP1 = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c7337f6a3249c7df
  have hBridge2 : q11EdgeS005G000082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP0 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4314012574730774161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (4314012574730774161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP0 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 0 q11EdgeS005G000082P00AtanP0 q11EdgeS005G000082P00AtanP1 q11EdgeS005G000082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94af46f09cd52b60 : q11EdgeS005G000082P00AtanP2 = N3.frac (18610704494935243315150631702385253921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP2_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP2 = N3.frac (18610704494935243315150631702385253921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_94af46f09cd52b60
  have hBridge2 : q11EdgeS005G000082P00AtanP1 = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c7337f6a3249c7df
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4314012574730774161 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (18610704494935243315150631702385253921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP1 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (18610704494935243315150631702385253921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18610704494935243315150631702385253921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (18610704494935243315150631702385253921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP1 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 1 q11EdgeS005G000082P00AtanP1 q11EdgeS005G000082P00AtanP2 q11EdgeS005G000082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50a46c18b92571f8 : q11EdgeS005G000082P00AtanP3 = N3.frac (80286813215749180940214501051093072678307388286890735281) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP3_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP3 = N3.frac (80286813215749180940214501051093072678307388286890735281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_50a46c18b92571f8
  have hBridge2 : q11EdgeS005G000082P00AtanP2 = N3.frac (18610704494935243315150631702385253921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_94af46f09cd52b60
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18610704494935243315150631702385253921 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (80286813215749180940214501051093072678307388286890735281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP2 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (80286813215749180940214501051093072678307388286890735281) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80286813215749180940214501051093072678307388286890735281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (80286813215749180940214501051093072678307388286890735281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP2 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 2 q11EdgeS005G000082P00AtanP2 q11EdgeS005G000082P00AtanP3 q11EdgeS005G000082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58cfa969eb458001 : q11EdgeS005G000082P00AtanP4 = N3.frac (346358321797802869973389319479574175144160088426149055941793227667645874241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP4_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP4 = N3.frac (346358321797802869973389319479574175144160088426149055941793227667645874241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58cfa969eb458001
  have hBridge2 : q11EdgeS005G000082P00AtanP3 = N3.frac (80286813215749180940214501051093072678307388286890735281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_50a46c18b92571f8
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80286813215749180940214501051093072678307388286890735281 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (346358321797802869973389319479574175144160088426149055941793227667645874241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP3 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (346358321797802869973389319479574175144160088426149055941793227667645874241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346358321797802869973389319479574175144160088426149055941793227667645874241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (346358321797802869973389319479574175144160088426149055941793227667645874241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP3 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 3 q11EdgeS005G000082P00AtanP3 q11EdgeS005G000082P00AtanP4 q11EdgeS005G000082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66c36bb1dcf38aff : q11EdgeS005G000082P00AtanP5 = N3.frac (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP5_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP5 = N3.frac (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_66c36bb1dcf38aff
  have hBridge2 : q11EdgeS005G000082P00AtanP4 = N3.frac (346358321797802869973389319479574175144160088426149055941793227667645874241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58cfa969eb458001
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346358321797802869973389319479574175144160088426149055941793227667645874241 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP4 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP4 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 4 q11EdgeS005G000082P00AtanP4 q11EdgeS005G000082P00AtanP5 q11EdgeS005G000082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa13f58f6023b6b4 : q11EdgeS005G000082P00AtanP6 = N3.frac (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanP6_exact : (q11EdgeS005G000082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P00AtanP6 = N3.frac (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_aa13f58f6023b6b4
  have hBridge2 : q11EdgeS005G000082P00AtanP5 = N3.frac (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_66c36bb1dcf38aff
  have hBridge3 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2077020119 : Int) * (2077020119 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4314012574730774161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P00AtanDown ^ 2) = (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanDown) := pow_two q11EdgeS005G000082P00AtanDown
  have hBridge10 : (q11EdgeS005G000082P00AtanDown ^ 2) = N3.frac (4314012574730774161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1494194155598369578655645973580381800006631658617599540400430283083075005239202606927578286801 : Int) * (4314012574730774161 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P00AtanP5 * (q11EdgeS005G000082P00AtanDown ^ 2)) = N3.frac (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P00AtanP5 * (q11EdgeS005G000082P00AtanDown ^ 2)) = q11EdgeS005G000082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P00AtanDown ^ 2) 5 q11EdgeS005G000082P00AtanP5 q11EdgeS005G000082P00AtanP6 q11EdgeS005G000082P00AtanP5_exact hBridge19
def q11EdgeS005G000082P00AtanSeries : QI := ⟨((1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081 : Rat) / (45045 * 2 ^ 468)), ((1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G000082P00AtanShifted : QI := ⟨((2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129 : Rat) / (4295825958251953125 * 2 ^ 468)), ((2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G000082P00AtanPositive : QI := ⟨((2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Rat) / (4295825958251953125 * 2 ^ 468)), ((2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS005G000082P00AtanValue : QI := ⟨((493174833337 : Rat) / 549755813888), ((246587416669 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_979f9a40fe77208d : q11EdgeS005G000082P00AtanSeries.lo = N3.frac (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4ff3aac515e71c5 : q11EdgeS005G000082P00AtanSeries.hi = N3.frac (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanSeries_exact : atser q11EdgeS005G000082P00AtanRatio = q11EdgeS005G000082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P00AtanRatio q11EdgeS005G000082P00AtanDown q11EdgeS005G000082P00AtanUp q11EdgeS005G000082P00AtanH0 q11EdgeS005G000082P00AtanP6 q11EdgeS005G000082P00AtanSeries
    q11EdgeS005G000082P00AtanDown_exact q11EdgeS005G000082P00AtanUp_exact q11EdgeS005G000082P00AtanH0_exact q11EdgeS005G000082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00AtanDown = N3.frac (2077020119) (68719476736) := by simp only [q11EdgeS005G000082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P00AtanUp = N3.frac (33232321905) (1099511627776) := by simp only [q11EdgeS005G000082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P00AtanH0 = N3.frac (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_eb9d08529aecc49c
  have hBridge7 : q11EdgeS005G000082P00AtanP6 = N3.frac (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_aa13f58f6023b6b4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 68719476736 ≤ (2077020119 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2077020119 : Int) * (8135223401867899991538888052774695573202991294526190395431936937953981165868345506308262074132380898290929889493 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (16897022678239250462706200256501776479642850189712752023736698715269673577655629721845501743897624595121554095695407709667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) = N3.frac (16897022678239250462706200256501776479642850189712752023736698715269673577655629721845501743897624595121554095695407709667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2077020119 : Int) * (6445972376340597336648040727928242079205593934622315919746391960200875103346062554272901126015406046072818148961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) = N3.frac (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat)) = N3.frac (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((16897022678239250462706200256501776479642850189712752023736698715269673577655629721845501743897624595121554095695407709667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) - ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat))) = N3.frac (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((16897022678239250462706200256501776479642850189712752023736698715269673577655629721845501743897624595121554095695407709667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (13388414312177660264695796613838363986812410139554920831687245478997064871055976144657345055231752661647484234420335946359 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1037321136228069186822884525784699891696034045596513098568525493284747237549239345943535612292293078144095196985408105093940838559878117874123951 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) + ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat))) = N3.frac (1037321136228069186822884525784699891696034045596513098568525493284747237549239345943535612292293078144095196985408105093940838559878117874123951) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33232321905 : Int) * 68719476736 - (2077020119 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P00AtanUp - q11EdgeS005G000082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1037321136228069186822884525784699891696034045596513098568525493284747237549239345943535612292293078144095196985408105093940838559878117874123951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) + ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P00AtanUp - q11EdgeS005G000082P00AtanDown)) = N3.frac (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P00AtanSeries.lo = N3.frac (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_979f9a40fe77208d
  have hBridge52 : q11EdgeS005G000082P00AtanSeries.hi = N3.frac (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4ff3aac515e71c5
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) - ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat))) = q11EdgeS005G000082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanH0) + ((q11EdgeS005G000082P00AtanDown * q11EdgeS005G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P00AtanUp - q11EdgeS005G000082P00AtanDown)) = q11EdgeS005G000082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6cf7916f2152dd8 : q11EdgeS005G000082P00AtanShifted.lo = N3.frac (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_452db7df1d23c4eb : q11EdgeS005G000082P00AtanShifted.hi = N3.frac (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanShifted_exact : atanS q11EdgeS005G000082P00AtanReduced = q11EdgeS005G000082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P00AtanReduced q11EdgeS005G000082P00AtanRatio q11EdgeS005G000082P00AtanIndex q11EdgeS005G000082P00AtanSeries q11EdgeS005G000082P00AtanShifted
    q11EdgeS005G000082P00AtanIndex_exact q11EdgeS005G000082P00AtanRatio_exact q11EdgeS005G000082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P00AtanSeries.lo = N3.frac (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_979f9a40fe77208d
  have hBridge9 : q11EdgeS005G000082P00AtanSeries.hi = N3.frac (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4ff3aac515e71c5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1037321136228069186730102814601308706061692175062613236139915491017631636185646734774085952735875163461619795752652059148723772815345189765856081 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P00AtanSeries.lo) = N3.frac (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1037321136259292913415802552122127308427215346951836675583601407691885800726435750146061713839751989924835438809257351868379944533137153108919471 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P00AtanSeries.hi) = N3.frac (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P00AtanShifted.lo = N3.frac (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6cf7916f2152dd8
  have hBridge21 : q11EdgeS005G000082P00AtanShifted.hi = N3.frac (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_452db7df1d23c4eb
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P00AtanSeries.lo) = q11EdgeS005G000082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P00AtanSeries.hi) = q11EdgeS005G000082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9746d84ac89a07c9 : q11EdgeS005G000082P00AtanPositive.lo = N3.frac (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e98f3c5a2503abb : q11EdgeS005G000082P00AtanPositive.hi = N3.frac (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P00AtanPositive_exact : atanP q11EdgeS005G000082P00AtanMagnitude = q11EdgeS005G000082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P00AtanMagnitude q11EdgeS005G000082P00AtanReduced q11EdgeS005G000082P00AtanShifted q11EdgeS005G000082P00AtanPositive
    q11EdgeS005G000082P00AtanReduced_exact q11EdgeS005G000082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00AtanMagnitude = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 163657967262500000000 < (205002621078871068237 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082P00AtanShifted.lo = N3.frac (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6cf7916f2152dd8
  have hBridge24 : q11EdgeS005G000082P00AtanShifted.hi = N3.frac (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_452db7df1d23c4eb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (2205778261905612248976947528220916000695707600642303721951023684642502914784688157932803471224113071904466080330743169049463086857433880456919897097930093096831 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P00AtanShifted.hi) = N3.frac (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (2205778261902634522353409454874565265983343286535212267529765546195571916699399768062606480847387841921442468912484065387580254130308042915233686793792924160129 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P00AtanShifted.lo) = N3.frac (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082P00AtanPositive.lo = N3.frac (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9746d84ac89a07c9
  have hBridge46 : q11EdgeS005G000082P00AtanPositive.hi = N3.frac (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e98f3c5a2503abb
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P00AtanShifted.hi) = q11EdgeS005G000082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P00AtanShifted.lo) = q11EdgeS005G000082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082P00AtanValue_exact : atanI q11EdgeS005G000082P00AtanArgument = q11EdgeS005G000082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P00AtanArgument q11EdgeS005G000082P00AtanMagnitude q11EdgeS005G000082P00AtanPositive q11EdgeS005G000082P00AtanValue
    q11EdgeS005G000082P00AtanMagnitude_exact q11EdgeS005G000082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00AtanArgument = N3.frac (205002621078871068237) (163657967262500000000) := by simp only [q11EdgeS005G000082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (163657967262500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 163657967262500000000 ≤ (205002621078871068237 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P00AtanPositive.lo = N3.frac (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9746d84ac89a07c9
  have hBridge10 : q11EdgeS005G000082P00AtanPositive.hi = N3.frac (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e98f3c5a2503abb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (986349666674 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1972621451558518335617250592147357644468313615022562030220619652831265764806233887303688040888293899384394680516159544529729575122509697681003956378624384303104 rfl
  have hInt13 : (2937079650617944464785663536948533643129927345990376624147637360735642914677225538814264131885866001020979390089904249971486447762941550315890484516175096320129 : Int) * 1099511627776 < ((986349666674 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1301423582031042902862178500484158780527663894193462172317352949377923908500567058319139547051854081684060098059266453971877037913585020270996043621375615696895 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P00AtanPositive.lo) = N3.frac (986349666674) 1099511627776 := root129_rdn_cert (986349666674 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((986349666676 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1972621482886489399964732620531833420546467700456422876407301409707545747603418537387677357735253871847466404982733009202739277558808447296139825043739158511615 rfl
  have hInt17 : (2937079650620922191425571835462832184034688805560625660693875386728654033775203791695507070629125235732117139447864093538711554382944517850084727885492738846591 : Int) * 1099511627776 ≤ (986349666676 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1301423550703071838514696472099683004449509808759601326130671192501643925703382408235150230204894109220988373592692989298867335477286270655860174956260841488384 rfl
  have hBridge18 : (rup q11EdgeS005G000082P00AtanPositive.hi) = N3.frac (986349666676) 1099511627776 := root129_rup_cert (986349666676 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P00AtanValue.lo = N3.frac (493174833337) (549755813888) := by simp only [q11EdgeS005G000082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P00AtanValue.hi = N3.frac (246587416669) (274877906944) := by simp only [q11EdgeS005G000082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (986349666674 : Int) * 549755813888 = (493174833337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P00AtanPositive.lo) = q11EdgeS005G000082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (986349666676 : Int) * 274877906944 = (246587416669 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P00AtanPositive.hi) = q11EdgeS005G000082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P00 : EV := ⟨⟨((373682284323 : Rat) / 1099511627776), ((186841142205 : Rat) / 549755813888)⟩, ⟨((591339753679 : Rat) / 1099511627776), ((295669876871 : Rat) / 549755813888)⟩, ⟨((493174833337 : Rat) / 549755813888), ((246587416669 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G000082P00AtU_exact : edge q11EdgeS005G000082P00U q11EdgeS005G000082Y = q11EdgeS005G000082P00 := by
  refine q11Edge082_exact q11EdgeS005G000082P00U q11EdgeS005G000082Y q11EdgeS005G000082P00LogArgument q11EdgeS005G000082P00AtanArgument q11EdgeS005G000082P00LogValue q11EdgeS005G000082P00AtanValue q11EdgeS005G000082P00
    q11EdgeS005G000082P00LogArgument_exact q11EdgeS005G000082P00AtanArgument_exact q11EdgeS005G000082P00LogValue_exact q11EdgeS005G000082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P00U = N3.frac (615007863236613204711) (459594294761086445000) := by simp only [q11EdgeS005G000082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (459594294761086445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 459594294761086445000 ≤ (615007863236613204711 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P00LogValue.lo = N3.frac (591339753679) (549755813888) := by simp only [q11EdgeS005G000082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P00LogValue.hi = N3.frac (295669876871) (274877906944) := by simp only [q11EdgeS005G000082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (591339753679 : Int) * (1099511627776 : Int) = (591339753679 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) = N3.frac (591339753679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (295669876871 : Int) * (549755813888 : Int) = (295669876871 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) = N3.frac (295669876871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P00AtanValue.lo = N3.frac (493174833337) (549755813888) := by simp only [q11EdgeS005G000082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P00AtanValue.hi = N3.frac (246587416669) (274877906944) := by simp only [q11EdgeS005G000082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((591339753679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-508171874097 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) - (1 : Rat)) = N3.frac (-508171874097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (615007863236613204711 : Int) * (-508171874097 : Int) * (505329271149324906164199096320000 : Int) = (-312529698445341200385085979270967 : Int) * 459594294761086445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) - (1 : Rat))) = N3.frac (-312529698445341200385085979270967) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (493174833337 : Int) * (1579153972341640331763122176 : Int) = (1513349826167918243061796875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.lo) = N3.frac (1513349826167918243061796875) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (505329271149324906164199096320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-312529698445341200385085979270967 : Int) * 1579153972341640331763122176 + (1513349826167918243061796875 : Int) * 505329271149324906164199096320000) * (505329271149324906164199096320000 : Int) = (171742245928392637394689020729033 : Int) * 505329271149324906164199096320000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.lo)) = N3.frac (171742245928392637394689020729033) (505329271149324906164199096320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((295669876871 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-254085937017 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254085937017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (615007863236613204711 : Int) * (-254085937017 : Int) * (252664635574662453082099548160000 : Int) = (-156264849203297852500589673687087 : Int) * 459594294761086445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) - (1 : Rat))) = N3.frac (-156264849203297852500589673687087) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (246587416669 : Int) * (789576986170820165881561088 : Int) = (756674913085493414973984375 : Int) * 91918858952217289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.hi) = N3.frac (756674913085493414973984375) (789576986170820165881561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-156264849203297852500589673687087 : Int) * 789576986170820165881561088 + (756674913085493414973984375 : Int) * 252664635574662453082099548160000) * (252664635574662453082099548160000 : Int) = (85871122984060040291085326312913 : Int) * 252664635574662453082099548160000 * 789576986170820165881561088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.hi)) = N3.frac (85871122984060040291085326312913) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (505329271149324906164199096320000 : Nat) := by decide +kernel
  have hInt79 : (373682284323 : Int) * 505329271149324906164199096320000 ≤ (171742245928392637394689020729033 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (171742245928392637394689020729033 : Int) * 1099511627776 < ((373682284323 : Int)+1) * 505329271149324906164199096320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.lo))) = N3.frac (373682284323) 1099511627776 := root129_rdn_cert (373682284323 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (252664635574662453082099548160000 : Nat) := by decide +kernel
  have hInt83 : ((373682284410 : Int)-1) * 252664635574662453082099548160000 < (85871122984060040291085326312913 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (85871122984060040291085326312913 : Int) * 1099511627776 ≤ (373682284410 : Int) * 252664635574662453082099548160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.hi))) = N3.frac (373682284410) 1099511627776 := root129_rup_cert (373682284410 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P00.g.lo = N3.frac (373682284323) (1099511627776) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (373682284323 : Int) * 1099511627776 = (373682284323 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.lo))) = q11EdgeS005G000082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P00.g.hi = N3.frac (186841142205) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (373682284410 : Int) * 549755813888 = (186841142205 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P00AtanValue.hi))) = q11EdgeS005G000082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P00.l.lo = N3.frac (591339753679) (1099511627776) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (591339753679 : Int) * 1099511627776 = (591339753679 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.lo) = q11EdgeS005G000082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P00.l.hi = N3.frac (295669876871) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (295669876871 : Int) * 549755813888 = (295669876871 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P00LogValue.hi) = q11EdgeS005G000082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P00.a.lo = N3.frac (493174833337) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (493174833337 : Int) * 549755813888 = (493174833337 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P00AtanValue.lo = q11EdgeS005G000082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P00.a.hi = N3.frac (246587416669) (274877906944) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (246587416669 : Int) * 274877906944 = (246587416669 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P00AtanValue.hi = q11EdgeS005G000082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P00_exact : edge (q11EdgeS005G000082X - pinnedEdge 0) q11EdgeS005G000082Y = q11EdgeS005G000082P00 := by
  rw [q11EdgeS005G000082P00U_exact]
  exact q11EdgeS005G000082P00AtU_exact

end Li2Lean.P0.Q11Data
end
